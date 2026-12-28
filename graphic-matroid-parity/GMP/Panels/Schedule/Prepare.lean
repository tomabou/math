import GMP.Panels.Schedule.Readers

namespace GMP.Panels.Kernel

open GMP.Cost GMP.Reduction.ArrayCode GMP.Search GMP.Shell


abbrev Pre := Feed × Trail.Library × Array Meta
abbrev Parts := ((Stack.Mask × Array GMP.Shell.Position × Array Gate) × Ancestry.Charts) ×
  (Bundle × Array Meta) × Trail.Library
abbrev Ready := (Assets × Commit.Draft) × Pre

def parts (z : Scope) : Run Parts :=
  two (two bases render) (two records library) z

theorem parts_checked : Checked Bit (fun x => keep x (parts x)) :=
  two_checked (two_checked bases_checked render_checked)
    (two_checked records_checked library_checked)

def built (z : Scope × Parts) : Ready :=
  let height := z.1.2.2.1
  let cap := z.1.1.1.1.2.1
  let ε := z.1.1.1.2
  let limit := z.1.2.2.2
  ((((height,cap),z.2.1.1),(((ε,height),limit),z.2.1.2,z.2.2.1.1)),
    (z.1.1,z.2.2.2,z.2.2.1.2))

theorem built_move : Move Bit built := by unfold built; certify_cost

def prepare (z : Feed) : Run Ready :=
  Cost.bind (stamp z) fun s =>
  let out := parts (z,s)
  (built ((z,s),out.1),out.2)

theorem prepare_checked : Checked Bit prepare :=
  .bind stamp_read (.output parts_checked built_move)

end GMP.Panels.Kernel
