"""Infinite periodic inputs for the LMP sharpness argument, calculated with integers."""

from fractions import Fraction
from itertools import product
from math import prod


def periodic_value(base, digits):
    numerator = 0
    for digit in digits:
        assert 0 <= digit < base
        numerator = base * numerator + digit
    return Fraction(numerator, base**len(digits) - 1)


def orbit(value, base, start, stride, samples):
    modulus = value.denominator
    position = value.numerator * pow(base, start, modulus) % modulus
    factor = pow(base, stride, modulus)
    for _ in range(samples):
        yield position
        position = position * factor % modulus


def check_rows(base, stride, rows):
    cases = tight = 0
    for choices in product(range(rows + 1), repeat=stride):
        digits = [int(choices[col] == row)
                  for row in range(rows) for col in range(stride)]
        value = periodic_value(base, digits)
        for start in range(stride):
            stream = list(orbit(value, base, start, stride, 3 * rows))
            observed = Fraction(sum(stream), len(stream) * value.denominator)
            assert observed <= Fraction(1, rows * (base - 1))
            if all(a < rows for a in choices):
                assert observed == Fraction(1, rows * (base - 1))
                tight += 1
            for j in range(1, len(stream) + 1):
                bound = (Fraction(1, rows) + Fraction(2, j)) / (base - 1)
                assert Fraction(sum(stream[:j]), j * value.denominator) <= bound
                cases += 1
    print(f'base {base}: {cases} finite windows on infinite periodic tails; '
          f'{tight} complete-cycle equalities')


def check_phases(base, periods, length, rows, phases):
    stride = prod(periods)
    start, = (k for k in range(stride)
              if all(k % period == phase for period, phase in zip(periods, phases)))
    head_words = [[0 if (i - ph) % a < length else base - 1 for i in range(a)]
                  for a, ph in zip(periods, phases)]
    # All residue classes have exactly one '1' per rows clock steps. Force one
    # carry into a protected digit, by setting the next column to 1 in row zero.
    choices = [(11 * j + 5) % rows for j in range(stride)]
    choices[start] = 2
    choices[(start + 1) % stride] = int(start + 1 == stride)
    tail_word = [int(choices[col] == row)
                 for row in range(rows) for col in range(stride)]
    words = head_words + [tail_word] * base
    values = [periodic_value(base, w) for w in words]
    z = sum(values)
    input_streams = [list(orbit(v, base, start, stride, rows)) for v in values]
    true_output = list(orbit(z, base, start, stride, rows))
    count = carried = 0
    for j, numerator in enumerate(true_output):
        tails = [Fraction(stream[j], v.denominator)
                 for stream, v in zip(input_streams, values)]
        actual = Fraction(numerator, z.denominator)
        assert sum(tails) % 1 == actual
        assert sum(tails[:len(periods)]) <= Fraction(len(periods), base**length)
        digit = int(base * actual)
        before_carries = sum(w[(start + j * stride) % len(w)] for w in words)
        carried += int(before_carries == 0 and digit != 0)
        count += int(digit == 0)
    assert carried >= 1
    assert 4 * count >= 3 * rows
    # In a full cycle (1) has no boundary cost.
    avg = Fraction(sum(true_output), rows * z.denominator)
    assert avg <= Fraction(len(periods), base**length) + Fraction(base, rows * (base - 1))
    # A single periodic digit in the protected column meets the global sparse
    # condition for rows<stride but makes every sampled digit nonzero.
    weak = [int(j == start) for j in range(stride)]
    weak_value = periodic_value(base, weak)
    assert rows < stride
    assert all(base * x // weak_value.denominator == 1
               for x in orbit(weak_value, base, start, stride, rows))
    print(f'base {base}, period {stride}, protected class {start}: {count}/{rows} '
          f'zero digits of the true sum, {carried} zero-input positions changed by carries; '
          f'global-only control has 0/{rows} zeros on that class')


if __name__ == '__main__':
    check_rows(2, 3, 2)
    check_rows(3, 4, 3)
    check_phases(2, (11, 13), 7, 48, (4, 8))
    check_phases(3, (7, 11), 5, 36, (3, 6))
