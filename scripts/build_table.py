import os
import json

os.chdir("../.lake/build/lib/lean")

decls = {}

for root, dirs, files in os.walk("."):
    for file in files:
        if file.endswith(".ilean"):
            with open(os.path.join(root, file)) as f:
                data = json.load(f)
            for k in data["decls"]:
                decls[k] = (root[2:] + "/" + file[:-6] + ".lean", data["decls"][k][0])

with open('../../../../scripts/table.json', 'w') as f:
    decls = {k: v for k, v in sorted(decls.items(), key=lambda item: item[1])}
    json.dump(decls, f, indent=4)
