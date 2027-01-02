import NR53.Fewer
import NR53.CleanCode
import NR53.PopulationCost

/-! Restrict the signatures to the remaining units, while retaining
the original side tables and the original price indices. -/
set_option autoImplicit false
namespace NR53.Forest
section
open Phase Finset
variable {m : ℕ} {w : Mem Bool} {t : TreeData} {a : Ids} {S : Selection m}

def subTree (a : Ids) (t : TreeData) : TreeData :=
  (t.1,tab 0 a.1 (fun j => t.2.1 (a.2 j)),
    grid false t.1 a.1 (fun i j => t.2.2.1 i (a.2 j)),t.2.2.2)

def simplify (m : ℕ) (w : Mem Bool) (t : TreeData) : TreeData :=
  let a := enumerate w m
  (t.1,t.2.1,t.2.2.1,(reroute a.1 (subTree a t)).2.2.2)

theorem subTree_spec {f : Fin a.1 → Fin m} (h : ∀ j, (f j).val = a.2 j.val) :
    readTree a.1 (subTree a t) = (readTree m t).reindex f := by
  simp only [readTree,subTree,Prices.reindex,Function.comp_def]
  congr 1
  · funext i; rw [tab_in _ _ i.isLt,h i]
  · funext j; ext i
    simp [grid,h i]

theorem simplify_spec (t : TreeData) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S) :
    ∃ f, readTree m (simplify m w t) = (readTree m t).fold f ∧
      (readTree m t).Respects S f ∧ ((readTree m t).fold f).Simple S := by
  obtain ⟨l,h,y⟩ := (enumerate_spec w m).labels (fun i => (v i).symm)
  let a := enumerate w m
  let f := route a.1 (subTree a t)
  have c : readTree a.1 (subTree a t) = (readTree m t).reindex l := subTree_spec y
  have r := respects a.1 (subTree a t)
  have s := simple a.1 (subTree a t)
  rw [c] at r s
  refine ⟨f,?_,Prices.pull_respects h r,Prices.pull_simple h s⟩
  have e := reroute_spec a.1 (subTree a t)
  have b := congrArg Prices.len e
  exact congrArg (fun g => Prices.mk (readTree m t).price (readTree m t).side g) b

end

/-! The indices for the smaller signature table are enumerated once. -/
section
open Finset Phase Locations Graph
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {m p n e M : I → ℕ} {g : I → Graph} {t : I → TreeData}
  {w : I → Mem Bool} {a : I → Mem ℤ} {T : I → ℝ}

theorem sub_bound (m : ℕ) (w : Mem Bool) : (enumerate w m).1 ≤ m := by
  obtain ⟨_,h,_⟩ := (enumerate_spec w m).labels (P := univ.filter (fun i => w i.val))
    (fun i => by simp)
  rw [← h.card]
  simpa using card_le_univ (univ.filter (fun i : Fin m => w i.val))

theorem paid_simplify (q : Square n T) (mx : ∀ i, m i < n i) (ex : ∀ i, (t i).1 < n i) :
    Paid F (fun i => (m i,w i,t i)) (fun i => simplify (m i) (w i) (t i)) T := by
  let b := fun i => (m i,w i,t i)
  let d := fun i => enumerate (w i) (m i)
  have u := Fixed.var (F := F) (X := ℕ × Mem Bool × TreeData)
  have x := Fixed.var (F := F) (X := (ℕ × Mem Bool × TreeData) × ℕ)
  have h := q.budget
  have s := Paid.input (F := F) (a := b) (T := T)
  have k := s.snd.snd
  have e : Paid F b d T := u.fst.enumerate (x.fst.snd.fst.get x.snd) b h
    (fun i => q.line i (mx i).le)
  have l (i) : (d i).1 < n i := (sub_bound _ _).trans_lt (mx i)
  have y := Fixed.var (F := F) (X := Ids × TreeData)
  have z := Fixed.var (F := F) (X := (Ids × TreeData) × ℕ)
  have r := Fixed.var (F := F) (X := ((Ids × TreeData) × ℕ) × ℕ)
  have j := (e.pair k).seq (y.fst.fst.payTab (.int 0)
    (z.fst.snd.snd.fst.get (z.fst.fst.snd.get z.snd)) _ h (fun i => q.line i (l i).le))
  have a := (e.pair k).seq (y.snd.fst.grid y.fst.fst (.bit false)
    ((r.fst.fst.snd.snd.snd.fst.get r.fst.snd).get (r.fst.fst.fst.snd.get r.snd))
      _ h (fun i => q.grid i (ex i).le (l i).le))
  have g : Paid F b (fun i => subTree (d i) (t i)) T :=
    k.fst.pair (j.pair (a.pair k.snd.snd.snd))
  have c := (e.fst.pair g).seq (paid_reroute h
    (fun i => by simpa only [Nat.cast_succ,subTree] using
      (q.rect i (Nat.succ_le_of_lt (l i)) (ex i)))
    (fun i => q.rect i (ex i).le (ex i)))
  exact k.fst.pair (k.snd.fst.pair (k.snd.snd.fst.pair c.snd.snd.snd))

end

end NR53.Forest
