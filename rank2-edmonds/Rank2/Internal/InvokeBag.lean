import Rank2.Internal.Directory

/-! A bound for all principal calls, including packing the instance,
dispatch, scatter, and handling a dynamically determined length. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Cut Polynomial
open Rank2.Prime (Edge)

variable {K : Type} [Field K] [DecidableEq K] {m n d w h : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {g : Gauge K} {z : Fin d → K} {P : ℕ[X]} {q : Pool d m}
    {σ : Fin n → Fin m} {r : Directory m} {s : ℝ}

def Library (q : Pool d m) (w : ℕ) (P : ℕ[X]) :=
  ∀ k hk, 5 ≤ k → PrincipalCorrect (q k hk) w P

def shape (d : ℕ) (i : Fin (m+1)) : Code (Desk d m) Flag :=
  let k : Code (Desk d m) Index := .seq .snd .fst
  Frag.both (.le k (.number i.val)) (.le (.number i.val) k)

def invoke (q : Pool d m) : Inspect (Desk d m) m :=
  Frag.seek (shape d) (fun i => solve (q i.val (Nat.le_of_lt_succ i.isLt))
    (Nat.le_of_lt_succ i.isLt)) (noWitness m)

def invokeW (m w : ℕ) := (m+1)*7+subW m m w

theorem shape_ok (g : Gauge K) (D : Docket d m K) (hr : Lists r σ) (i : Fin (m+1)) :
    Tests g (shape d i) (D,r) (i.val = n) 6 0 := by
  have hp := Peek.snd (A := Docket d m) (B := ListW m) g D r
  have hk := hp.left.cost (h := 0) trivial
  have hi := Cost.number g (A := Desk d m) (D,r) i.val
  have he := (hk.le hi).both (hi.le hk)
  rw [hr.count] at he
  exact he.iff ⟨fun h => le_antisymm h.2 h.1,fun e => ⟨e.ge,e.le⟩⟩

theorem invoke_ok (hi : Setup g h z a C b) (hr : Lists r σ)
    (hp : Naji.Prime (Edge (view (Rect.normal a C b) σ))) (hq : Library q w P) :
    Checks g (invoke q) (desk z a C b r) a C b (Quiet (Rect.normal a C b) σ)
      (invokeW m w) (subH P m h d) := by
  have hs (i : Fin (m+1)) := (shape_ok g (Docket.data z a C b) hr i).weaken le_rfl
    (Nat.zero_le (subH P m h d))
  have hh (i : Fin (m+1)) (he : i.val = n) :
      Checks g (solve (q i.val (Nat.le_of_lt_succ i.isLt)) (Nat.le_of_lt_succ i.isLt))
        (desk z a C b r) a C b (Quiet (Rect.normal a C b) σ) (subW m m w) (subH P m h d) := by
    subst n
    refine (solve_ok hi hr _ hp (hq _ _ (by simpa using hp.large))).weaken ?_ le_rfl
    have := hr.le
    unfold subW Read.dataW Read.scatterW Code.matCost
    nlinarith
  unfold invoke invokeW
  simpa only [Fintype.card_fin,desk] using Checks.seek (r := noWitness m)
    (q := fun i : Fin (m+1) => solve (q i.val (Nat.le_of_lt_succ i.isLt)) (Nat.le_of_lt_succ i.isLt))
    hs hh (fun e => (e ⟨n,Nat.lt_succ_of_le hr.le⟩ rfl).elim)

theorem libraries (hp : PrincipalSpeed s) (hs : 2 ≤ s) :
    ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧
      ∀ d m, c*width m ^ 2 ≤ d → ∃ (q : Pool d m) (w : ℕ),
        Library q w P ∧ (w:ℝ) ≤ D*(width m:ℝ)^s := by
  classical
  obtain ⟨c,D,P,hD,hp⟩ := hp
  refine ⟨c,D+1,P,by positivity,?_⟩
  intro d m hd
  let w := ⌈D*(width m:ℝ)^s⌉₊
  have hh (k) (hk : k ≤ m) :
      ∃ p : Atom d k, 5 ≤ k → PrincipalCorrect p w P := by
    by_cases hn : 5 ≤ k
    · have h := Nat.add_le_add_left hk 1
      obtain ⟨q,t,hq,ht⟩ := hp d k hn
        ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left h 2)).trans hd)
      have hw : t ≤ w := by
        apply Nat.cast_le (α := ℝ) |>.mp
        exact ht.trans ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h) (by linarith)) hD.le).trans
          (Nat.le_ceil _))
      exact ⟨q,fun _ K _ _ g h z a C b hz h₂ ha hc hb hi =>
        (hq K g h z a C b hz h₂ ha hc hb hi).weaken hw le_rfl⟩
    exact ⟨noWitness k,fun h => (hn h).elim⟩
  choose q hq using hh
  refine ⟨q,w,hq,?_⟩
  have hu : (1:ℝ) ≤ (width m:ℝ) := by exact_mod_cast Nat.le_add_right 1 m
  have he := Real.one_le_rpow hu (by linarith : 0 ≤ s)
  have hl : (w:ℝ) < D*(width m:ℝ)^s+1 := Nat.ceil_lt_add_one (by positivity)
  linarith

end Rank2.Internal.Sack
