"""
Test base program generation to detect errors in the generation pipeline.

This script generates 1000 base programs and catches any errors that occur
during generation, storing them in the error_cases directory for debugging.
"""

import sys
import os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

import time
import traceback
import random
import json
import multiprocessing as mp
from datetime import datetime
from collections import defaultdict

from generator.DAG.DAG import SingleSinkDAGGen
from generator.program.program import Program
from error.Error import GenerationError
from pbt.util import run_in_subprocess, MP_CONTEXT


def _format_profile_summary(results: list[dict]) -> str:
    """Build a compact timing summary for a batch of execution results."""
    elapsed = [r.get("elapsed_s") for r in results if r and r.get("elapsed_s") is not None]
    if not elapsed:
        return "profile: no timing data"
    avg_s = sum(elapsed) / len(elapsed)
    max_s = max(elapsed)
    min_s = min(elapsed)
    ok_count = sum(1 for r in results if r and r.get("ok"))
    parts = [
        f"profile: avg={avg_s:.2f}s min={min_s:.2f}s max={max_s:.2f}s "
        f"ok={ok_count}/{len(results)}"
    ]

    startup = [
        r.get("profile", {}).get("startup_s")
        for r in results
        if r and r.get("profile", {}).get("startup_s") is not None
    ]
    body = [
        r.get("profile", {}).get("body_s")
        for r in results
        if r and r.get("profile", {}).get("body_s") is not None
    ]
    masters = sorted({
        r.get("profile", {}).get("spark_master")
        for r in results
        if r and r.get("profile", {}).get("spark_master")
    })
    if startup:
        parts.append(f"startup_avg={sum(startup)/len(startup):.2f}s")
    if body:
        parts.append(f"body_avg={sum(body)/len(body):.2f}s")
    if masters:
        parts.append(f"master={','.join(masters)}")
    return " ".join(parts)


def get_a_single_sink_program() -> Program:
    """Generate a random single-sink DAG program."""
    n2 = random.choices([0, 1, 1, 2, 3], k=1)[0]
    n1 = random.choices([1, 2, 3, 4, 5, 6, 7, 8, 9], k=1)[0]
    n0 = random.choices(list(range(1, n2 + 2)), k=1)[0]

    program = Program().decide_parameters(dag_gen=SingleSinkDAGGen(n0, n1, n2))
    return program


def store_error(e: Exception, iteration: int, seed: int = None,
                program_code: str = None, error_dir: str = "error_cases/base_gen") -> None:
    """
    Store generation error for debugging.

    Args:
        e: Exception that occurred
        iteration: Iteration number
        seed: Random seed used
        program_code: Generated program code (if available)
        error_dir: Base directory for storing errors
    """
    ts = datetime.now().strftime("%Y%m%d_%H%M%S")
    folder = f"{error_dir}/{ts}_{iteration}"
    os.makedirs(folder, exist_ok=True)

    # Store error log
    tb_txt = "".join(traceback.format_exception(type(e), e, e.__traceback__))
    with open(f"{folder}/error.log", "w") as f:
        f.write(tb_txt)
        f.write(f"\niteration: {iteration}\n")
        f.write(f"seed: {seed}\n")
        f.write(f"timestamp: {ts}\n")

    # Store program code if available
    if program_code:
        with open(f"{folder}/a.py", "w") as f:
            f.write(program_code)

    # Store metadata
    meta = {
        "iteration": iteration,
        "seed": seed,
        "timestamp": ts,
        "error_type": type(e).__name__,
        "error_message": str(e),
    }
    with open(f"{folder}/meta.json", "w") as f:
        json.dump(meta, f, indent=2)


def test_base_program_generation(num_programs: int = 1000) -> None:
    """
    Generate base programs and track any errors.

    Args:
        num_programs: Number of programs to generate (default: 1000)
    """
    print(f"Starting base program generation test...")
    print(f"Target: {num_programs} programs")
    print(f"=" * 70)

    successful = 0
    failed = 0
    error_details = {}

    start_time = time.time()

    for i in range(num_programs):
        seed = random.randint(0, 2**31 - 1)
        random.seed(seed)

        try:
            # Generate program
            program = get_a_single_sink_program()
            code = program.emit_code()

            successful += 1

            # Print progress every 100 iterations
            if (i + 1) % 100 == 0:
                elapsed = time.time() - start_time
                rate = (i + 1) / elapsed
                print(f"[{i+1:4d}/{num_programs}] Success: {successful:4d} | "
                      f"Failed: {failed:4d} | Rate: {rate:.1f} prog/s")

        except Exception as e:
            failed += 1
            error_type = type(e).__name__

            # Track error types
            if error_type not in error_details:
                error_details[error_type] = 0
            error_details[error_type] += 1

            # Store the error
            try:
                program_code = program.emit_code() if 'program' in locals() else None
            except:
                program_code = None

            store_error(e, i + 1, seed=seed, program_code=program_code)

            # Print error info
            print(f"[{i+1:4d}] ERROR ({error_type}): {str(e)[:60]}")

    elapsed = time.time() - start_time
    success_rate = (successful / num_programs) * 100 if num_programs > 0 else 0

    print(f"=" * 70)
    print(f"Test completed in {elapsed:.2f} seconds")
    print(f"Total programs generated: {num_programs}")
    print(f"Successful: {successful} ({success_rate:.1f}%)")
    print(f"Failed: {failed}")

    if error_details:
        print(f"\nError breakdown:")
        for error_type, count in sorted(error_details.items(), key=lambda x: -x[1]):
            print(f"  {error_type}: {count}")

    return successful, failed, error_details


def _classify_runtime_error(result: dict) -> str:
    """
    Classify runtime errors by their type.

    Returns:
        "UNRESOLVED_COLUMN", "AMBIGUOUS_REFERENCE", "AnalysisException",
        "timeout", or "other"
    """
    if result.get("kind") == "timeout":
        return "timeout"

    # Try to extract error type from the exception type or message
    etype = result.get("etype", "")

    # These are the most common semantic errors
    if "UNRESOLVED_COLUMN" in etype:
        return "UNRESOLVED_COLUMN"
    if "AMBIGUOUS_REFERENCE" in etype:
        return "AMBIGUOUS_REFERENCE"
    if "AnalysisException" in etype:
        return "AnalysisException"

    # Also check in error log file if available
    if "dir" in result:
        error_log_path = f"{result['dir']}/error.log"
        if os.path.exists(error_log_path):
            with open(error_log_path, "r") as f:
                log_content = f.read()
                if "UNRESOLVED_COLUMN" in log_content:
                    return "UNRESOLVED_COLUMN"
                if "AMBIGUOUS_REFERENCE" in log_content:
                    return "AMBIGUOUS_REFERENCE"
                if "AnalysisException" in log_content:
                    return "AnalysisException"

    return "other"


def _worker_exec_program(args: tuple, result_queue: mp.Queue, idx: int):
    """Worker function for parallel program execution."""
    seed, code, exec_id = args
    meta = {
        "seed": seed,
        "execution_id": exec_id,
    }
    result = run_in_subprocess(code, meta, error_dir="error_cases/base_run_subproc")
    result_queue.put((idx, result))


def test_base_program_run(num_gen: int = 1000, num_threads: int = 1,
                          profile: bool = False) -> None:
    """
    Generate and execute base programs.

    Tries to generate num_gen programs, ignoring generation errors,
    then executes the successfully generated ones and reports runtime errors.

    Args:
        num_gen: Number of generation attempts (default: 1000)
        num_threads: Number of parallel worker threads (default: 1)
    """
    print(f"Starting base program generation and execution test...")
    print(f"Generation attempts: {num_gen}")
    print(f"Parallel workers: {num_threads}")
    print(f"=" * 70)

    # Generation phase: generate programs, discard generation errors
    print(f"Phase 1: Generating {num_gen} programs...")
    start_time = time.time()

    generated_programs = []
    for i in range(num_gen):
        seed = random.randint(0, 2**31 - 1)
        random.seed(seed)

        try:
            program = get_a_single_sink_program()
            code = program.emit_code(profile=profile)
            generated_programs.append((seed, code, i))
        except GenerationError:
            # Silently drop generation errors
            pass
        except Exception:
            # Silently drop other generation errors
            pass

        # Print progress every 100 iterations
        if (i + 1) % 100 == 0:
            elapsed = time.time() - start_time
            rate = (i + 1) / elapsed
            print(f"[{i+1:4d}/{num_gen}] Generated: {len(generated_programs):4d} | "
                  f"Rate: {rate:.1f} prog/s")

    gen_elapsed = time.time() - start_time
    print(f"Generation phase completed in {gen_elapsed:.2f}s")
    print(f"Successfully generated programs: {len(generated_programs)}/{num_gen}")
    print(f"=" * 70)

    # Execution phase: run generated programs
    print(f"Phase 2: Executing {len(generated_programs)} programs...")
    exec_start_time = time.time()

    if num_threads == 1:
        # Sequential execution
        results = []
        for i, (seed, code, exec_id) in enumerate(generated_programs):
            meta = {"seed": seed, "execution_id": exec_id}
            result = run_in_subprocess(code, meta, error_dir="error_cases/base_run_subproc")
            results.append(result)

            # Print progress every 100 executions
            if (i + 1) % 100 == 0:
                elapsed = time.time() - exec_start_time
                rate = (i + 1) / elapsed
                print(f"[{i+1:4d}/{len(generated_programs)}] Executed | Rate: {rate:.1f} prog/s")
    else:
        # Parallel execution using multiprocessing
        results = [None] * len(generated_programs)
        result_queue = MP_CONTEXT.Queue()

        # Process in batches of num_threads
        for batch_start in range(0, len(generated_programs), num_threads):
            batch = generated_programs[batch_start:batch_start + num_threads]
            processes = []

            # Start worker processes for this batch
            for idx, (seed, code, exec_id) in enumerate(batch):
                global_idx = batch_start + idx
                p = MP_CONTEXT.Process(
                    target=_worker_exec_program,
                    args=((seed, code, exec_id), result_queue, global_idx)
                )
                p.start()
                processes.append(p)

            # Wait for batch to complete
            for p in processes:
                p.join()

            # Collect results from queue
            while not result_queue.empty():
                idx, result = result_queue.get_nowait()
                results[idx] = result

            elapsed = time.time() - exec_start_time
            rate = (batch_start + len(batch)) / elapsed
            line = f"[{batch_start + len(batch):4d}/{len(generated_programs)}] Executed | Rate: {rate:.1f} prog/s"
            if profile:
                batch_results = [results[batch_start + i] for i in range(len(batch))]
                line += f" | {_format_profile_summary(batch_results)}"
            print(line)

    # Collect statistics
    runtime_errors = defaultdict(int)
    success_count = 0

    for result in results:
        if result["ok"]:
            success_count += 1
        else:
            error_type = _classify_runtime_error(result)
            runtime_errors[error_type] += 1

    exec_elapsed = time.time() - exec_start_time
    total_elapsed = time.time() - start_time

    # Print results
    print(f"=" * 70)
    print(f"Execution phase completed in {exec_elapsed:.2f}s")
    print(f"Total test time: {total_elapsed:.2f}s")
    print(f"=" * 70)
    print(f"Results:")
    print(f"  Successful executions: {success_count}/{len(results)}")

    if runtime_errors:
        print(f"  Runtime errors:")
        for error_type in ["UNRESOLVED_COLUMN", "AMBIGUOUS_REFERENCE", "AnalysisException", "timeout", "other"]:
            if error_type in runtime_errors:
                count = runtime_errors[error_type]
                print(f"    {error_type}: {count}")
    print(f"=" * 70)


def test_bulk_run(num_threads: int = 8, log_path: str = "bulk_run.log",
                  profile: bool = False) -> None:
    """
    Continuously generate and execute programs until interrupted (Ctrl+C).

    Each iteration generates exactly num_threads programs (retrying on generation
    errors, which are silently counted), then runs them all in parallel.
    Runtime errors are stored as usual; statistics are printed after each batch
    and also written to log_path.

    Args:
        num_threads: Batch size / number of parallel workers (default: 8)
        log_path: Path to log file for progress output (default: bulk_run.log)
    """
    total_gen_attempts = 0
    total_gen_success = 0
    total_gen_errors = 0
    total_run_success = 0
    total_run_errors = defaultdict(int)
    batch_num = 0
    exec_id = 0
    start_time = time.time()

    log_file = open(log_path, "a", buffering=1)  # line-buffered

    def tee(msg: str = "", end: str = "\n") -> None:
        print(msg, end=end)
        log_file.write(msg + end)

    tee(f"Starting bulk mode (batch_size={num_threads}). Press Ctrl+C to stop.")
    tee(f"Log: {os.path.abspath(log_path)}")
    tee(f"=" * 70)

    try:
        while True:
            batch_num += 1
            batch_programs = []
            batch_gen_start = time.time()

            # Keep generating until we have a full batch
            while len(batch_programs) < num_threads:
                total_gen_attempts += 1
                seed = random.randint(0, 2**31 - 1)
                random.seed(seed)
                try:
                    program = get_a_single_sink_program()
                    code = program.emit_code(profile=profile)
                    batch_programs.append((seed, code, exec_id))
                    exec_id += 1
                    total_gen_success += 1
                except Exception:
                    total_gen_errors += 1
            batch_gen_elapsed = time.time() - batch_gen_start

            # Run batch in parallel
            batch_exec_start = time.time()
            result_queue = MP_CONTEXT.Queue()
            processes = []
            for idx, args in enumerate(batch_programs):
                p = MP_CONTEXT.Process(
                    target=_worker_exec_program,
                    args=(args, result_queue, idx)
                )
                p.start()
                processes.append(p)
            for p in processes:
                p.join()
            batch_exec_elapsed = time.time() - batch_exec_start

            # Collect results
            batch_run_errors = defaultdict(int)
            batch_run_success = 0
            batch_results = []
            while not result_queue.empty():
                _idx, result = result_queue.get_nowait()
                batch_results.append(result)
                if result["ok"]:
                    batch_run_success += 1
                    total_run_success += 1
                else:
                    error_type = _classify_runtime_error(result)
                    batch_run_errors[error_type] += 1
                    total_run_errors[error_type] += 1

            # Log after each batch
            elapsed = time.time() - start_time
            total_run = total_run_success + sum(total_run_errors.values())
            line = (f"[Batch {batch_num:4d}] elapsed={elapsed:6.0f}s | "
                    f"gen ok={total_gen_success} err={total_gen_errors} | "
                    f"run ok={total_run_success}/{total_run}")
            if batch_run_errors:
                err_str = " ".join(f"{k}:{v}" for k, v in sorted(batch_run_errors.items()))
                line += f" | batch_errs: {err_str}"
            if profile:
                line += (
                    f" | gen_t={batch_gen_elapsed:.2f}s exec_t={batch_exec_elapsed:.2f}s "
                    f"{_format_profile_summary(batch_results)}"
                )
            tee(line)

    except KeyboardInterrupt:
        elapsed = time.time() - start_time
        total_run = total_run_success + sum(total_run_errors.values())
        tee(f"\n{'=' * 70}")
        tee(f"Bulk mode stopped after {elapsed:.1f}s  ({batch_num} batches)")
        tee(f"  Generation attempts:  {total_gen_attempts}")
        tee(f"  Generation successes: {total_gen_success}")
        tee(f"  Generation errors:    {total_gen_errors}")
        tee(f"  Run total:            {total_run}")
        tee(f"  Run successes:        {total_run_success}")
        if total_run_errors:
            tee(f"  Run errors:")
            for error_type in ["UNRESOLVED_COLUMN", "AMBIGUOUS_REFERENCE", "AnalysisException", "timeout", "other"]:
                if error_type in total_run_errors:
                    tee(f"    {error_type}: {total_run_errors[error_type]}")
        tee(f"{'=' * 70}")
    finally:
        log_file.close()


def test_single_program_with_seed(seed: int, run: bool = False) -> bool:
    """
    Generate and optionally execute a single program with a specific seed for debugging.

    Args:
        seed: Random seed to use
        run: If True, also execute the program; if False, just generate and display

    Returns:
        bool: True if successful, False if failed
    """
    print(f"Testing single program with seed: {seed}")
    print(f"=" * 70)

    random.seed(seed)

    try:
        # Generate program
        program = get_a_single_sink_program()
        code = program.emit_code(profile=run)

        print(f"Program generation successful!")
        print(f"=" * 70)
        print(f"Generated code:")
        print(f"=" * 70)
        print(code)
        print(f"=" * 70)

        if run:
            # Execute the generated program
            print(f"Executing program...")
            print(f"=" * 70)
            meta = {"seed": seed, "execution_id": 0}
            result = run_in_subprocess(code, meta, error_dir="error_cases/base_run_subproc")

            if result["ok"]:
                print(f"Execution successful!")
            else:
                error_type = _classify_runtime_error(result)
                print(f"Execution failed!")
                print(f"Error type: {error_type}")

                # Show detailed error information
                if result.get("msg"):
                    print(f"Error message: {result['msg']}")
                if result.get("failing_line"):
                    print(f"Failing line: {result['failing_line']}")
                if result.get("failing_code"):
                    print(f"Code snippet: {result['failing_code']}")

                # Show the problematic line in context
                if result.get("failing_line"):
                    lines = code.split('\n')
                    failing_line = result['failing_line']
                    start = max(0, failing_line - 3)
                    end = min(len(lines), failing_line + 2)
                    print(f"\nContext (lines {start+1}-{end}):")
                    for i in range(start, end):
                        marker = ">>>" if i+1 == failing_line else "   "
                        print(f"{marker} {i+1:3d}: {lines[i]}")

                if "dir" in result:
                    print(f"\nFull error log stored in: {result['dir']}/error.log")
            print(f"=" * 70)

        return True

    except Exception as e:
        print(f"Program generation failed!")
        print(f"=" * 70)
        print(f"Error type: {type(e).__name__}")
        print(f"Error message: {str(e)}")
        print(f"=" * 70)
        print(f"Traceback:")
        print(f"=" * 70)
        traceback.print_exc()
        print(f"=" * 70)

        return False


if __name__ == "__main__":
    # Parse command line arguments
    import argparse

    parser = argparse.ArgumentParser(
        description="Test base program generation with multiple modes"
    )
    parser.add_argument(
        "--seed",
        type=int,
        default=None,
        help="Random seed for single program debugging"
    )
    parser.add_argument(
        "--run",
        action="store_true",
        help="Run generation and execution mode (discard generation errors, report runtime errors)"
    )
    parser.add_argument(
        "--thread",
        "-t",
        type=int,
        default=1,
        help="Number of parallel workers for --run mode (default: 1)"
    )
    parser.add_argument(
        "--bulk",
        action="store_true",
        help="Run continuously until Ctrl+C, generating and executing in batches of --thread size"
    )
    parser.add_argument(
        "--profile",
        action="store_true",
        help="Print lightweight timing summaries for each execution batch"
    )
    parser.add_argument(
        "num_programs",
        type=int,
        nargs="?",
        default=1000,
        help="Number of programs to generate (default: 1000)"
    )

    args = parser.parse_args()

    if args.seed is not None:
        # Single program debugging mode
        # If --run is also specified, execute the program; otherwise just show generated code
        success = test_single_program_with_seed(args.seed, run=args.run)
        sys.exit(0 if success else 1)
    elif args.bulk:
        # Continuous bulk mode
        test_bulk_run(num_threads=args.thread, profile=args.profile)
        sys.exit(0)
    elif args.run:
        # Generation + execution mode (batch)
        test_base_program_run(num_gen=args.num_programs, num_threads=args.thread, profile=args.profile)
        sys.exit(0)
    else:
        # Batch generation mode (original behavior)
        successful, failed, errors = test_base_program_generation(args.num_programs)
        sys.exit(0 if failed == 0 else 1)
