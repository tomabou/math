import FastLDMI.Audit.Carry.Public

/-!
# Invariants for cargo at actual activity boundaries

`FastLDMI.Audit.Carry.routed` propagates an arbitrary predicate on cargo to
all activity inputs and outputs in a routed execution, subject to the four
transition rules in `Policies`. In particular, `Carry.command` covers every
actual command and its returned page. No hypothesis about the predicate on
an absent packet is needed.
-/
