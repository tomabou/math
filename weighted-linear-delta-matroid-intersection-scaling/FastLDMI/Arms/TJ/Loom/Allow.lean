import FastLDMI.Arms.TJ.Loom.Assign

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Loom

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c u : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {W : Site V K} {Q R : List (Site V K)} {z y : ℕ}
    {b : ℕ} {G : TF.Book V K b} {price : V → ℤ} {o : Extended.Reply V K}
    {U U' U'' : List (TF.Entry V K)} {e e' : TF.Entry V K}
    {P L M : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {tgt : Fin n → Finset V} {l : ℕ}
    {C : Board (Fin n) K} {J : List (Label (Fin n) K)} {T : List (Fin n × Fin n)}
open Shield

variable {N N' : List (Block V K)} {Z : Block V K}

/-- Point tests of `i ∈ erased D m s` are evaluated by three bit reads
for `s[i], D[i], s[m[i]]` and one read of `m[i]`. -/
def allow (d : Axis V) (s D : Finset V) (m : V → V) (i : ℕ) :
    ℕ → List (Block V K) → Measured Bool
  | _,[] => ⟨false,steps [.read,.jump,.write]⟩
  | l,Z::N =>
    let stop := l+(Z.o.api.width+1)
    let part := steps [
      .read,.read,.jump,.read,.write,.read,.read,.add,.jump,.read,
      .read,.jump,.read,.read,.jump,.write,.read,.jump]
    if i < stop then
      if i = l then
        ⟨decide (Z.o.pivot ∉ erased D m s),
          part + steps [
      .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
      .read,.jump,.write,.write]⟩
      else
        let t := live d s D m Z.zone Z.o (l+Z.o.api.width-i)
        ⟨t.result,part+steps [
      .read,.read,.add,.add,.read,.jump,.write,.write]+t.time⟩
    else
      let t := allow d s D m i stop N
      ⟨t.result,part+steps [.read,.jump,.write]+t.time⟩

def openSet (d : Axis V) (s D : Finset V) (m : V → V) (N : List (Block V K))
    (n : ℕ) : Measured (Finset (Fin n)) :=
  ⟨univ.filter (fun i => (allow d s D m i.val 0 N).result),
    steps [.read,.read,.write] +
    ∑ i : Fin n, (steps [
      .read,.read,.jump,.read,.read,.jump,.write,.write] + (allow d s D m i.val 0 N).time)⟩

theorem Links.allow_time (z : Links h B s D m c v tgt l N P) :
    (allow d s D m k l N).time ≤ 90*width (flat N)+3 := by
  induction z with
  | nil => exact le_rfl
  | @cons l N P X o b G pos a _ _ _ ih =>
    have t := live_time (d:=d) (s:=s) (D:=D) (m:=m) (t:=X.site.zone)
      (o:=o) (k:=l+o.api.width-k)
    rw [← a.rule.dim] at t
    change _ ≤ 90*(o.api.width+1 + width (flat N))+3
    rw [allow]
    have w := a.good.size
    split
    · split <;> simp only [steps,List.length_cons,List.length_nil] <;> omega
    simp only [steps,List.length_cons,List.length_nil,w]
    omega

theorem Links.open_time (z : Links h B s D m c v tgt 0 N P) :
    (openSet d s D m N n).time ≤ 100*(n+1)^2 := by
  obtain ⟨_,g,t⟩ := z.reference
  have h := g.end_eq
  rw [zero_add,← t.width_eq] at h
  refine (Nat.add_le_add_left (sum_le_sum (s:=univ) (fun (i : Fin n) _ =>
    Nat.add_le_add_left (z.allow_time (d:=d) (k:=i.val)) 8)) 3).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,h]
  ring_nf
  omega

end Loom

end
end FastLDMI.Arms.TJ
