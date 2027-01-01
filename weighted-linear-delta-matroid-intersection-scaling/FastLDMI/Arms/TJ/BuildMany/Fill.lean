import FastLDMI.Arms.TJ.BuildMany.Index

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace BuildMany

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s D : Finset V} {r : V → K} {j k : V}
    {C : V → V → K} {l : List V}
    {n c b f q : ℕ} {v : Fin n → V → K} {z : Fin n → Finset V}
    {L : List (Band (Fin n) V K)} {N : List (Loom.Block V K)}
    {J : V → Board (Fin n) K} {T : List (Fin n × Fin n)}
    {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : Fin n → Fin n → K} {S : Finset (Lane.Idx A (Fin n))}
    {a₀ : A} {a : Finset (Fin n)} {axis : Axis A}
    {W : List (Label (Lane.Idx A (Fin n)) K)}
    {o : Order (Lane.Idx A (Fin n))} {mask : ℕ → Bool}
    {F G : TF.Book V K W.length} {e : Fin W.length} {pick : Fin W.length → V}

open Lane Loom Queue

variable {x : V} {P : List (Site V K)} {y : Many.Extended.Reply V K} {k u : ℕ}
open Gather

/-- A shared transit table and one numerical row per listed source. -/
structure Panel (V K : Type) (n : ℕ) where
  sources : V → Board (Fin n) K
  transit : Fin n → Fin n → K
  tags : List (Fin n × Fin n)
  allowed : Finset (Fin n)

def fees (n : ℕ) (N : List (Block V K)) (C : V → V → K) : List V → ℕ
  | [] => steps [.read,.jump,.write]
  | i::l => steps [
      .read,.read,.jump,.read,.read,.jump,.read,.read,.write,.write,
      .write,.write] +
      (fill n (Loom.flat N) (C i)).time + fees n N C l

/-- `sources` uses sparse V-addresses. The fixed zero row used at
setup occupies one ordinary segment. -/
def panel (d : Axis V) (B : Matrix V V K) (s D : Finset V) (m : V → V)
    (x : V) (l : List V) (C : V → V → K) (N : List (Block V K)) (n : ℕ) :
    Measured (Panel V K n) :=
  let p := setup n B ⟨s,x,0⟩ (Loom.flat N)
  let u := openSet d s D m N n
  let src := fun j => if j ∈ x::l then (fill n (Loom.flat N) (C j)).result else 0
  ⟨⟨fun j => (src j,p.result.1.2),p.result.1.2,p.result.2,u.result⟩,
    mount N + p.time + u.time + fees n N C (x::l) +
      n*steps [.read,.jump,.write,.write] + steps [
      .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
      .read,.jump,.read,.read,.jump,.write,.write,.write,.write,.write]⟩

theorem fee_le (u : Links h B s D m c v z 0 N L) (C : V → V → K) (l : List V) :
    fees n N C l ≤ (c+100)*(n+1)*l.length + 3 := by
  induction l with
  | nil => simp [fees,steps]
  | cons i l ih =>
    have y := u.fill_bound (C i)
    simp only [fees,steps,List.length_cons,List.length_nil]
    ring_nf at y ih ⊢
    omega

theorem panel_spec (d : Axis V)
    (p : Many.Input h B s D m (x::l) C) (u : Links h B s D m c v z 0 N L)
    (w : Slice h B s (sites L)) :
    let b := (panel d B s D m x l C N n).result
    Program h B s (x::l) C v z L b.sources b.tags (designation (x::l)) b.transit := by
  refine ⟨Source.designate p.distinct,⟨p.distinct,p.span,w,u.ready,?_,?_⟩,
    fun _ _ => rfl,⟨pin x l⟩⟩
  · intro j a
    simp only [panel,if_pos a]
    exact u.grid (A:=⟨s,x,C j⟩) w.march p.sparse p.clean.alt (p.zero j a)
  exact (u.table x).schedule u.all

end BuildMany

end
end FastLDMI.Arms.TJ
