import sys,pathlib,re
root=pathlib.Path(__file__).resolve().parents[1]
active={'WITH_'+a for a in sys.argv[2:]}
def expand(path):
    output=[]; stack=[True]
    for line in path.read_text().splitlines():
        m=re.fullmatch(r'#ifdef (WITH_\w+)',line)
        if m:
            stack.append(stack[-1] and m[1] in active)
            continue
        if re.match(r'#if(n?def)?\b',line):stack.append(stack[-1] if stack[-1] is False else None)
        if line=='#else' and len(stack)>1 and stack[-1] is not None:
            stack[-1]=bool(stack[-2]) and not stack[-1]
            continue
        if line=='#endif' and len(stack)>1:
            controlled=stack.pop() is not None
            if controlled:continue
        if any(x is False for x in stack):continue
        m=re.fullmatch(r'#include "(.+?)"',line)
        if m:output.append(expand(root/m[1]))
        else:output.append(line)
    return '\n'.join(output)
pathlib.Path(sys.argv[1]).write_text(expand(root/'main.cpp')+'\n')
