"""Archive a self-contained candidate using two-space indentation for upload."""
import sys
from pathlib import Path

source, destination = map(Path, sys.argv[1:])
lines = []
for line in source.read_text().splitlines():
    line = line.rstrip()
    if line and not line.lstrip().startswith('//'):
        spaces = len(line) - len(line.lstrip())
        lines.append(' ' * (spaces // 2) + line.lstrip())
destination.write_text('\n'.join(lines) + '\n')
