---- MODULE Smoke ----
\* tla2tools.jar と CommunityModules-deps.jar の組み合わせが動くかを確かめる最小の仕様
EXTENDS Naturals, Json, IOUtils, Sequences
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == ToJson(x) \in STRING
====
