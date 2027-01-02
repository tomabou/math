import NR15.Root.TFLoop

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.TF
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur NR15.Root.Loom NR15.Root.Seat

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V G : Finset I} {v : Seed F} {f g : I → F} {ρ : I → ℕ}
    {L M : List (Section I F)} {i j k : I} {a b m n d r q : ℕ}
    {A : Inventory F} {w : Label F} {x : Request F} {u : Kit F} {y : Package F}

local notation "sz" => Fintype.card I

variable {B : Batch F} {r₀ z : Round F}

theorem init_plan (t : (Partition.plan F).Runs x A n) :
    (init F).Runs x (start x A) n := ⟨(x,A),⟨rfl,t⟩,⟨rfl,(Partition.plan F).pos t⟩⟩

theorem shift_ok (h : Seat.volume (r₀.2,B)+1 ≤ n) :
    (shift F).Runs (r₀,B) (feed r₀ B) n :=
  ⟨((r₀,B),accept r₀.2 B),⟨rfl,rfl,h⟩,⟨rfl,by omega⟩⟩

theorem direct_job
    (c : B = prepare F (directArg x (A.2 m) u.2.1))
    (q : Seat.cost (directArg x (A.2 m) u.2.1).1+1 ≤ n)
    (b : Seat.volume (u,B)+1 ≤ n) :
    (machine F).direct.Runs (set x A m u) (set x A (m+1) (accept u B)) n :=
  ⟨(set x A m u,B),⟨rfl,c,q⟩,shift_ok (r₀:=set x A m u) b⟩

theorem first_job
    (t : (init F).Runs (childArg x (A.2 m) u.2.1) z n) :
    (machine F).fork.Runs (set x A m u) (set x A m u,z) n := ⟨rfl,t⟩

theorem merge_job
    (c : B = receive (receiveArg x (A.2 m) y))
    (q : Wires.len y.1.1+1 ≤ n)
    (b : Seat.volume (u,B)+1 ≤ n) :
    (machine F).pop.Runs (set x A m u,y) (set x A (m+1) (accept u B)) n :=
  ⟨((set x A m u,y),B),⟨rfl,c,q⟩,(set x A m u,B),
    ⟨rfl,by omega⟩,shift_ok (r₀:=set x A m u) b⟩

theorem answer_job
    (a : (enter F).Runs (resultArg x u) y n) :
    (machine F).answer.Runs (set x A m u) y n :=
  ⟨resultArg x u,⟨rfl,(enter F).pos a⟩,a⟩

end NR15.Root.TF
