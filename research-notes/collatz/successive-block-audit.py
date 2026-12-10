"""Exact witness construction for consecutive growing Hilbert and Collatz blocks."""


def valuation(n, base):
    exponent = 0
    while n % base == 0:
        n //= base
        exponent += 1
    return exponent


def hilbert_step(n):
    quotient, residue = divmod(n, 4)
    return (1, 5, 4, 4)[residue] * quotient + (0, 3, 4, 4)[residue]


def collatz_shortcut(n):
    return (3 * n + 1) // 2 if n % 2 else n // 2


def lift_blocks(base, multiplier, blocks):
    """Solve the successive block congruences by one lift per block."""
    seed, stride = 0, 1
    slope, offset = 1, 0
    for length, unit_residue, correction in blocks:
        power = base**length
        denominator = base * power
        numerator_slope = multiplier**length
        numerator_offset = correction * power
        required_residue = unit_residue * power
        digit = (required_residue - offset) * pow(slope, -1, denominator) % denominator
        seed += stride * digit
        stride *= denominator
        offset = (numerator_slope * (slope * digit + offset) + numerator_offset) // denominator
        slope *= numerator_slope
    return seed, stride


def replay(n, base, multiplier, shift, step, blocks):
    for length, unit, correction in blocks:
        x = n + shift
        assert valuation(x, base) == length
        assert (x // base**length) % base == unit
        step_count = length + (2 if base == 4 and unit != 3 else 1)
        for _ in range(step_count):
            n = step(n)
        exact_return = (multiplier**length * (x // base**length) + correction) // base
        assert n + shift == exact_return
    return n


def audit_divisions(name, base, multiplier, shift, step, growing, dividing, gains, losses):
    prefix = [growing] * gains
    word = prefix + [dividing] * losses
    seed, _ = lift_blocks(base, multiplier, word)
    start = seed - shift
    assert replay(start, base, multiplier, shift, step, prefix) > start
    end = replay(start, base, multiplier, shift, step, word)
    assert end > start
    print(f"{name}: {gains} growing blocks then {losses} divisions, start {start}, end {end}")


def audit(name, base, multiplier, length, unit, correction, shift, step):
    for count in (1, 2, 4, 8, 12):
        seed, stride = lift_blocks(base, multiplier, [(length, unit, correction)] * count)
        assert seed > shift
        smallest_start = seed - shift
        n = replay(smallest_start, base, multiplier, shift, step, [(length, unit, correction)] * count)
        assert n > smallest_start
        print(f"{name}: {count:2} growing blocks, least start {smallest_start}, class modulus {stride}")


if __name__ == "__main__":
    audit("Hilbert", 4, 5, 7, 1, 23, 7, hilbert_step)
    audit("Collatz", 2, 3, 2, 1, 1, 1, collatz_shortcut)
    audit_divisions("Hilbert", 4, 5, 7, hilbert_step, (7, 1, 23), (0, 3, 21), 8, 1)
    audit_divisions("Collatz", 2, 3, 1, collatz_shortcut, (2, 1, 1), (0, 1, 1), 12, 2)
