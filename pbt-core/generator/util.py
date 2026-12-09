import random
import datetime

def sample_int(lower: int = 0, upper: int = 100) -> int:
    return random.randint(lower, upper)
def sample_string(min_length: int = 0, max_length: int = 5, letters: str = None) -> str:
    length = random.randint(min_length, max_length)
    letters = letters or 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'
    return ''.join(random.choice(letters) for _ in range(length))

def sample_column_name(min_length: int = 2, max_length: int = 5) -> str:
    """Generate a column name using only lowercase letters.
    This avoids case-sensitivity issues in Spark where 'a' and 'A' are ambiguous."""
    length = random.randint(min_length, max_length)
    letters = 'abcdefghijklmnopqrstuvwxyz'
    return ''.join(random.choice(letters) for _ in range(length))
def sample_bool() -> bool:
    return random.choice([True, False])
def sample_biased_bool(true_prob: float = 0.1) -> bool:
    return random.random() < true_prob
def sample_float(lower: float = 0.0, upper: float = 100.0) -> float:
    return random.uniform(lower, upper)
def sample_double(lower: float = 0.0, upper: float = 100.0) -> float:
    return random.uniform(lower, upper)
def sample_date(start_date: str = "2000-01-01", end_date: str = "2020-12-31") -> str:
    start = datetime.date.fromisoformat(start_date)
    end = datetime.date.fromisoformat(end_date)
    days = (end - start).days
    result = start + datetime.timedelta(days=random.randint(0, days))
    return result.isoformat()
def sample_timestamp(start_timestamp: str = "2000-01-01 00:00:00", end_timestamp: str = "2020-12-31 23:59:59") -> str:
    start = datetime.datetime.fromisoformat(start_timestamp)
    end = datetime.datetime.fromisoformat(end_timestamp)
    total_seconds = int((end - start).total_seconds())
    result = start + datetime.timedelta(seconds=random.randint(0, total_seconds))
    return result.strftime("%Y-%m-%d %H:%M:%S")
def sample_from(options: list) -> any:
    return random.choice(options)
def sample_from_with_weights(options_with_weights: list) -> any:
    options, weights = zip(*options_with_weights)
    return random.choices(options, weights=weights, k=1)[0]
def sample_subset(options: list, k: int = None, replace: bool = False) -> list:
    if k is None:
        # randomly keep each element with probability 0.5
        return [item for item in options if random.choice([True, False])]
    
    if isinstance(options, set):
        options = list(options)

    if replace:
        return [random.choice(options) for _ in range(k)]
    else:
        return random.sample(options, k)
def random_shuffle(items: list) -> list:
    random.shuffle(items)
    return items