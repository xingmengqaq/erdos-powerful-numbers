"""Stage the exact upstream modules for the joint radical and effective abc bounds using Python 3."""
import argparse
from hashlib import sha1
from pathlib import Path
import tarfile
import urllib.request

REVISION = "2c4c41bc28c6b9ea621a8ca587988cfff55c269c"
ROOT = Path(__file__).resolve().parent
BASE = ROOT / "upstream"
URL = f"https://codeload.github.com/openai/math/tar.gz/{REVISION}"


def blob(data):
    # The object ID as defined by the upstream Git repository.
    return sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()


def module_hashes():
    table = {}
    for line in (ROOT / "upstream-files.txt").read_text(encoding="utf8").splitlines():
        digest, module = line.split()
        if not module.startswith("OAI.") or not all(s.isidentifier() for s in module.split(".")):
            raise ValueError(module)
        table[module.replace(".", "/") + ".lean"] = digest
    if len(table) != 750:
        raise ValueError("Unexpected number of Lean modules")
    return table


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-dir", type=Path,
                        help="Use the lean directory of a local openai/math checkout")
    args = parser.parse_args()
    expected = module_hashes()
    todo = set(expected)
    for name in expected:
        out = BASE / name
        if out.is_file() and blob(out.read_bytes()) == expected[name]:
            todo.remove(name)

    def save(name, data):
        if blob(data) != expected[name]:
            raise ValueError(f"Wrong upstream content for {name}. Check revision and LF endings.")
        out = BASE / name
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(data)
        todo.remove(name)

    if args.lean_dir:
        for name in sorted(todo):
            save(name, (args.lean_dir / name).read_bytes())
    elif todo:
        print("Reading the upstream archive. Only the required proof sources are retained.")
        with urllib.request.urlopen(URL, timeout=360) as remote, tarfile.open(
                mode="r|gz", fileobj=remote) as archive:
            for item in archive:
                if not item.isfile():
                    continue
                name = item.name.partition("/lean/")[2]
                if name in todo:
                    save(name, archive.extractfile(item).read())
                    if not todo:
                        break
    if todo:
        raise RuntimeError(f"Missing {len(todo)} modules, including {min(todo)}")
    print(f"Checked {len(expected)} Lean sources at openai/math {REVISION}")


if __name__ == "__main__":
    main()
