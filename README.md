# DualVeri (ICSE 2027)

**Agentic Proof and Property-Based Testing via Property-Templates in Data-Intensive Computing**

Seongmin Lee, Yaoxuan Wu, and Miryung Kim. [Paper on arXiv](https://arxiv.org/abs/2607.09072)

This repository accompanies our ICSE 2027 paper, [Agentic Proof and Property-Based Testing via Property-Templates in Data-Intensive Computing](https://web.cs.ucla.edu/~miryung/Publications/ICSE2027-DualVeri-AgenticProofPBT.pdf), by Seongmin Lee\*, Yaoxuan Wu\*, and Miryung Kim (UCLA) (\*equal co-first authors). DualVeri is an agentic, dual-track validation framework for Apache Spark. It uses property templates, which are parameterized forms of recurring correctness patterns, for two tasks. It formally verifies the properties in Lean 4, and it turns them into executable property-based tests (PBTs). Property templates increase agentic proof success by up to 2.6× (avg. 1.6×) and reduce proof hallucinations by 59%. Template-guided PBT synthesis reduces intent misalignments from 19 to 1 and cuts synthesis cost by up to 6.5× (avg. 4.0×). This paper served as a basis for the PLDI 2026 keynote, *Happiness U-Curve: Navigating the AI Validation Bottleneck with Conformance Testing and Proof-Engineering* ([abstract](https://pldi26.sigplan.org/details/pldi-2026-papers/2/Happiness-U-Curve-Navigating-the-AI-Validation-Bottleneck-with-Conformance-Testing-a), [slides](https://web.cs.ucla.edu/~miryung/PLDI2026-Keynote-AI-Bottleneck-MiryungKim.pdf), [video](https://www.youtube.com/live/i5Vooz7o074?t=1202s)).

If you use DualVeri in your research, please cite:

```bibtex
@inproceedings{lee2027dualveri,
  title     = {Agentic Proof and Property-Based Testing via Property-Templates in Data-Intensive Computing},
  author    = {Lee, Seongmin and Wu, Yaoxuan and Kim, Miryung},
  booktitle = {Proceedings of the 49th IEEE/ACM International Conference on Software Engineering (ICSE)},
  year      = {2027}
}
```

## Quick start

Download the AE image from the [reviewer release](https://github.com/UCLA-SEAL/DualVeri/releases/tag/icse2027-ae) and run the offline checks with Docker.

```bash
docker load -i dualveri-ae-amd64.tar.zst
docker run --rm --network none --hostname localhost dualveri:ae
```

If the download is split into `.part-*` files, load it with `cat dualveri-ae-amd64.tar.zst.part-* | docker load`.

## Artifact contents

- Docker and native setup, API key requirements, and commands for each experiment. [Reproduce experiments](REPRODUCE.md)
- The 400 property cards, corresponding Template tests, and final evaluation outcomes. [Property results](results/properties.csv)
- Lean proof outcomes, review labels, and paths to the 250 generated proofs. [Proof review](results/proof-review.csv)
- Definitions of the four template families and their property inventory. [Template specification](TemplateSpec.pdf)

## Citation

```bibtex
@inproceedings{lee2027dualveri,
  author    = {Lee, Seongmin and Wu, Yaoxuan and Kim, Miryung},
  title     = {Agentic Proof and Property-Based Testing via Property-Templates in Data-Intensive Computing},
  booktitle = {Proceedings of the {IEEE}/{ACM} 49th International Conference on Software Engineering ({ICSE})},
  year      = {2027}
}
```
