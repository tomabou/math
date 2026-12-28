import GMP.Near.Engine

open GMP.Near.Engine

#guard (shortPlan 4 true (48,11,128)).1 ==
    (GMP.Near.Scale.chip 48,GMP.Near.Partition.smallFactor true 4*128,11)
#guard (longPlan 4 false (48,11,128)).1 == GMP.Near.Partition.smallFactor false 4*128+11
#guard (GMP.Near.Scale.compute (48,3)).1 ==
    (GMP.Near.Scale.jump 48,GMP.Near.Scale.period 48 3,3^20,GMP.Near.Scale.chip 48)

#print axioms GMP.Near.Engine.complete
#print axioms GMP.Near.Engine.Bounds.short
#print axioms GMP.Near.Engine.Bounds.long
#print axioms GMP.Near.Engine.Resident.begin_spec
#print axioms GMP.Near.Engine.Resident.probe_spec
#print axioms GMP.Near.Engine.Resident.end_spec
#print axioms GMP.Near.Engine.Frame.hot_update
#print axioms GMP.Near.Engine.Frame.cold_update
