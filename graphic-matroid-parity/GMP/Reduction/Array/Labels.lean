import GMP.Reduction.Array.CheckFlags

/-! # Verified scalar label reduction on arbitrary input multiplicities -/

namespace GMP.Reduction.ArrayCode

open GMP.Cost

variable {n m : ℕ}

/-- Standard representation of a finite selection by membership bits. -/
def Represents (S : Finset (Fin m)) : Array ℕ → Prop :=
  Mask m (fun j => ∃ p ∈ S, p.val = j)

theorem Represents.size {S : Finset (Fin m)} {a} (h : Represents S a) :
    a.size = m := Mask.size h

theorem Represents.mem {S : Finset (Fin m)} {a} (h : Represents S a) (p : Fin m) :
    load a p.val = 1 ↔ p ∈ S := by
  rw [Mask.mem h _ p.isLt]
  constructor
  · rintro ⟨q,hq,e⟩
    exact Fin.ext e ▸ hq
  · exact fun hp => ⟨p,hp,rfl⟩

theorem represents_of_mem {S : Finset (Fin m)} {a : Array ℕ} (sz : a.size = m)
    (h : ∀ p, load a p.val = 1 ↔ p ∈ S) : Represents S a := by
  refine ⟨sz,?_⟩
  intro j hj
  let p := (⟨j,hj⟩ : Fin m)
  change load a p.val = 1 ↔ _
  rw [h]
  refine ⟨fun hp => ⟨p,hp,rfl⟩,?_⟩
  rintro ⟨q,hq,e⟩
  exact (show q = p from Fin.ext e) ▸ hq

def pickup (a : Array ℕ) (i : ℕ) := Cost.read a i 0

def flagLabels (x : Input) (ids : Array ℕ) :=
  Cost.bind (size ids) fun m => mark m m (survivor x.2 ids) (pickup ids)

def labels (x : Input) := Cost.bind (order x) (flagLabels x)

section Syntax

variable {F E : Type} [Field F] [DecidableEq F]

theorem exprPickup : ReadDigit F pickup :=
  Expr.read .index (.fst .arg) (.snd .arg) (.lit .index 0)

theorem checkedFlagLabels :
    Checked F (fun z : Input × Array ℕ => keep z.1 (flagLabels z.1 z.2)) := by
  unfold flagLabels
  apply letKeep
  · exact .size (.snd .arg)
  have src : View F (fun z : (Input × Array ℕ) × ℕ => (z.1.1.2,z.1.2)) :=
    .pair (.snd (.fst (.fst .arg))) (.snd (.fst .arg))
  have code := checkedMark (n := fun z : (Input × Array ℕ) × ℕ => z.2)
    (m := fun z => z.2) (.snd .arg) (.snd .arg)
    (exprSurvivor.focus src) (exprPickup.focus (.snd (.fst .arg)))
  exact Checked.output code (.split (.comp .fst .fst) .arg)

theorem checkedLabels : Checked F (fun x => keep x (labels x)) :=
  joinKeep (p := order) (q := flagLabels) checkedOrder checkedFlagLabels

end Syntax

variable (G : Instance (Fin n) (Fin m))

private theorem selected {ps : List (Fin m)} {ids : Array ℕ}
    (hs : ps.Pairwise (Earlier (digits G))) (perm : ps.Perm (List.finRange m))
    (ids_eq : ids.toList = ps.map Fin.val) {i : ℕ} (hi : i < ps.length) :
    ((survivor (encode G).2 ids i).1 = true ↔ ps[i] ∈ G.retained) ∧
    (pickup ids i).1 = ps[i].val ∧
    (survivor (encode G).2 ids i).2 + (pickup ids i).2 ≤ 104 := by
  rw [survivor_eq G ids_eq hi]
  exact ⟨decide_eq_true_iff.trans (retained_iff G hs perm hi),load_map ids_eq hi,le_rfl⟩

theorem flagLabels_spec {ps : List (Fin m)} {ids : Array ℕ}
    (hs : ps.Pairwise (Earlier (digits G))) (perm : ps.Perm (List.finRange m))
    (ids_eq : ids.toList = ps.map Fin.val) :
    Represents G.retained (flagLabels (encode G) ids).1 ∧
    (flagLabels (encode G) ids).2 ≤ 5+112*m := by
  have len := perm.length_eq.trans List.length_finRange
  have sz : ids.size = m := by rw [← Array.length_toList,ids_eq,List.length_map,len]
  have fact := fun {i : ℕ} (hi : i < ps.length) => selected G hs perm ids_eq hi
  obtain ⟨mask,cost⟩ := mark_spec (n := m) (m := m)
    (accept := survivor (encode G).2 ids) (address := pickup ids) (c := 104)
    (fun i hi => (fact (len.symm ▸ hi)).2.2)
  rw [flagLabels,Cost.bind,size]
  dsimp only
  rw [sz]
  refine ⟨mask.congr ?_,by omega⟩
  intro j _
  constructor
  · rintro ⟨i,hi,yes,e⟩
    have hl : i < ps.length := by omega
    obtain ⟨ok,atPos,_⟩ := fact hl
    exact ⟨ps[i],ok.mp yes,atPos.symm.trans e⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨i,rfl⟩ := List.get_of_mem (perm.mem_iff.mpr (List.mem_finRange p))
    obtain ⟨ok,atPos,_⟩ := fact i.isLt
    exact ⟨i.val,i.isLt.trans_eq len,ok.mpr hp,atPos⟩

theorem bind_bound {X Y : Type} (p : Run X) (f : X → Run Y) (P : Y → Prop)
    {a b c : ℕ} (left : p.2 ≤ a) (out : P (f p.1).1)
    (right : (f p.1).2 ≤ b) (budget : a+b+1 ≤ c) :
    P (Cost.bind p f).1 ∧ (Cost.bind p f).2 ≤ c :=
  ⟨out,(Nat.add_le_add_right (Nat.add_le_add left right) 1).trans budget⟩

/-- Includes source-label enumeration, all four stable counting passes,
adjacent comparisons, invalidity tests and all output writes. -/
theorem labels_spec :
    Represents G.retained (labels (encode G)).1 ∧
    (labels (encode G)).2 ≤ 77 + 44*n + 463*m := by
  obtain ⟨eq,price⟩ := order_spec G
  obtain ⟨good,work⟩ := flagLabels_spec G (sort_order G (List.pairwise_lt_finRange m))
    (sort_perm G _) eq
  exact bind_bound _ _ _ price good work (by omega)

end GMP.Reduction.ArrayCode
