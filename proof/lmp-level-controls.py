"""Check the nested dimension construction on the actual unsigned digit words."""

from fractions import Fraction


def pack(word, base):
    value = 0
    for digit in word:
        value = base * value + digit
    return value


def join(left, right):
    return {u + v for u in left for v in right}


def phase_words(alphabet, width):
    """All factors of length width in arbitrary concatenations, including boundaries."""
    block = len(next(iter(alphabet)))
    words = set()
    for offset in range(block):
        needed = width
        partial = {()}
        cursor = offset
        while needed:
            amount = min(block - cursor, needed)
            fragments = {word[cursor:cursor + amount] for word in alphabet}
            partial = join(partial, fragments)
            needed -= amount
            cursor = 0
        words.update(partial)
    return words


def audit(base, alphabet, bits):
    a = len(next(iter(alphabet)))
    zero = (0,) * a
    assert zero in alphabet and all(min(word) < base - 1 for word in alphabet)
    lower, upper, count = {zero}, alphabet, 0
    width = 2 * a + 1
    previous = phase_words(lower, width), phase_words(upper, width)
    counts = []
    for level, bit in enumerate(bits, start=1):
        first = upper if bit else lower
        lower, upper = join(first, lower), join(first, upper)
        count = 2 * count + bit
        assert lower <= upper
        assert (len(lower), len(upper)) == (len(alphabet)**count, len(alphabet)**(count + 1))
        assert all(len(word) == a * 2**level for word in upper)
        physical_points = {Fraction(pack(word, base), base**len(word)) for word in upper}
        assert len(physical_points) == len(upper)
        assert all(min(word) < base - 1 for word in upper)
        languages = phase_words(lower, width), phase_words(upper, width)
        assert previous[0] <= languages[0] <= languages[1] <= previous[1]
        previous = languages
        counts.append((len(lower), len(upper), len(languages[0]), len(languages[1])))
    return counts


if __name__ == "__main__":
    ternary = {(0, 0), (0, 1), (1, 0)}
    held_out = {(0, 0, 0), (4, 0, 2), (0, 4, 1)}
    for p, a, bits in [(3, ternary, (1, 0, 1)), (5, held_out, (0, 1, 1))]:
        print(f"base {p}, bits {bits}, aligned counts and phase language sizes {audit(p, a, bits)}")
    wrong = join({(1, 0)}, {(0, 0)})
    baseline = phase_words({(0, 0)}, 5)
    assert next(iter(baseline)) == (0,) * 5
    assert (0,) * 5 not in phase_words(wrong, 5)
    print("omitting the lower word from the first half loses the five-zero word at every phase")
