import os
import subprocess
import sys
import xml.etree.ElementTree as ET


def get_field(elem, names):
  """Check attributes first, then child tags, matching any alias in `names`."""
  for name in names:
    val = elem.get(name)
    if val and val.strip():
      return val.strip()
    child = elem.find(name)
    if child is not None and child.text and child.text.strip():
      return child.text.strip()
  return ""


def build_transition_label(trans):
  """Combine input, guard, output, and assignment into a clean edge label."""
  inp = get_field(trans, ["input", "event", "trigger"])
  guard = get_field(trans, ["guard", "cond", "condition"])
  out = get_field(trans, ["output", "action"])
  assign = get_field(trans, ["assignment", "assign", "update", "effect"])

  # Top line: input [guard] / output
  top_parts = []
  if inp:
    top_parts.append(inp)
  if guard:
    top_parts.append(f"[{guard}]")
  if out:
    top_parts.append(f"/ {out}")

  lines = []
  if top_parts:
    lines.append(" ".join(top_parts))
  if assign:
    lines.append(assign)

  # Fallback if the transition uses a single generic 'label' attribute/tag
  if not lines:
    fallback = get_field(trans, ["label", "name"])
    if fallback:
      lines.append(fallback)

  # Escape quotes and join with Graphviz newline (\n)
  return "\\n".join(lines).replace('"', '\\"')


# 1. Get filename from CLI argument OR prompt the user
if len(sys.argv) > 1:
  xml_file = sys.argv[1]
else:
  xml_file = input("Enter the XML file path: ").strip().strip('"').strip("'")

if not os.path.isfile(xml_file):
  print(f"Error: File '{xml_file}' not found.")
  sys.exit(1)

base_name = os.path.splitext(xml_file)[0]
dot_file = f"{base_name}.dot"
png_file = f"{base_name}.png"

tree = ET.parse(xml_file)
root = tree.getroot()

dot = [
    "digraph TransitionSystem {",
    "  rankdir=LR;",
    '  graph [nodesep=0.6, ranksep=0.9];',
    '  node [shape=circle, fontname="Helvetica", fontsize=11];',
    '  edge [fontname="Helvetica", fontsize=10];',
    '  start [shape=point, width=0.15];',
]

# 2. States (supports <state> or <location>)
states = root.findall(".//state") or root.findall(".//location")
for state in states:
  sid = state.get("id")
  label = get_field(state, ["name", "label"]) or sid
  is_final = state.get("final") == "true" or state.find("final") is not None
  is_init = (
      state.get("initial") == "true" or state.find("initial") is not None
  )

  shape = "doublecircle" if is_final else "circle"
  dot.append(f'  "{sid}" [label="{label}", shape={shape}];')
  if is_init:
    dot.append(f'  start -> "{sid}";')

# 3. Transitions
for trans in root.findall(".//transition"):
  src = get_field(trans, ["from", "source", "src"])
  dst = get_field(trans, ["to", "target", "dst"])
  lbl = build_transition_label(trans)
  dot.append(f'  "{src}" -> "{dst}" [label=" {lbl} "];')

dot.append("}")

with open(dot_file, "w", encoding="utf-8") as f:
  f.write("\n".join(dot))

# 4. Render directly to PNG
subprocess.run(["dot", "-Tpng", dot_file, "-o", png_file], check=True)
print(f"Saved diagram to {png_file}")
