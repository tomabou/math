import GMP.Shell.Siblings

/-!
# Closure lists for maximal shells

Every unit and every zero copy occurs once via its first global name.
The entire list can be discarded when a short-policy shell is closed.
-/

namespace GMP.Shell.Closures

open GMP.Cost GMP.Reduction.ArrayCode

def key (a : Array Meta) (n i : ℕ) :=
  Cost.bind (Cost.mod i 2) fun b =>
  branch (Cost.eq b 0) (fun _ =>
    Cost.bind (Cost.read a i Meta.blank) fun x =>
    Cost.bind (Cost.eq x.kind 3) fun unit =>
    Cost.bind (Cost.eq x.kind 4) fun zero =>
    branch (Cost.disj unit zero)
      (fun _ => branch (Cost.lt x.shell n) (fun _ => ret x.shell) (fun _ => ret 0))
      (fun _ => ret 0))
    (fun _ => ret 0)

def eligible (a : Array Meta) (H i : ℕ) :=
  let x := Meta.readAt a i
  decide (i%2 = 0 ∧ (x.kind = 3 ∨ x.kind = 4) ∧ x.shell = H)

def members (a : Array Meta) (H : ℕ) := (List.range a.size).filter (eligible a H)

def build (a : Array Meta) : Run Groups :=
  Cost.bind (size a) fun n =>
  Cost.bind (tabulate n ret) fun ids =>
  group (key a n) ids n

section Syntax

variable {F E : Type} [Field F] [DecidableEq F]

theorem readKey : ReadDigit F (fun z : Array Meta × ℕ => key z.1 z.2) := by
  dsimp only [ReadDigit]
  certify_cost

theorem checkedBuild {a : E → Array Meta} (ha : View F a) :
    Checked F (fun x => keep x (build (a x))) := by
  unfold build
  apply letKeep
  · exact .size ha
  have ids := checkedIds (E := E × ℕ) (F := F) (.snd .arg)
  have groups := checkedGroup (E := (E × ℕ) × Array ℕ)
    (readKey.focus (.pair (.comp (.fst (.fst .arg)) ha) (.snd (.fst .arg))))
    (.snd .arg) (.snd (.fst .arg))
  exact .pipe ids (.output groups (.split (.comp .fst .fst) .arg))

end Syntax

variable {a : Array Meta} {r : Groups} {H : ℕ}

theorem key_spec (a : Array Meta) (i : ℕ) (pos : 0 < a.size) :
    let x := Meta.readAt a i
    let out := key a a.size i
    out.1 = (if i%2 = 0 ∧ (x.kind = 3 ∨ x.kind = 4) ∧ x.shell < a.size then x.shell else 0) ∧
    out.1 < a.size ∧ out.2 ≤ 14 := by
  by_cases even : i%2 = 0 <;>
    by_cases unit : (a[i]?.getD Meta.blank).kind = 3 <;>
    by_cases zero : (a[i]?.getD Meta.blank).kind = 4 <;>
    by_cases lt : (a[i]?.getD Meta.blank).shell < a.size <;>
    simp [key,branch,Cost.bind,Cost.mod,Cost.read,Cost.eq,Cost.lt,Cost.disj,ret,
      Meta.readAt,even,unit,zero,lt,pos]

theorem key_match (a : Array Meta) (hH : 0 < H) (lim : H < a.size) (i : ℕ) :
    ((key a a.size i).1 == H) = eligible a H i := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,(key_spec a i (by omega)).1]
  simp only [eligible,decide_eq_true_eq]
  split <;> grind

structure Listed (a : Array Meta) (r : Groups) : Prop where
  offsets : r.1.size = a.size
  size : r.2.size = a.size
  valid : ∀ H, H+1 < a.size →
    load r.1 H ≤ load r.1 (H+1) ∧ load r.1 (H+1) ≤ r.2.size
  list : ∀ H, 0 < H → H+1 < a.size → Groups.slice r H = members a H

theorem build_spec (a : Array Meta) (pos : 0 < a.size) :
    Listed a (build a).1 ∧ (build a).2 ≤ 31+107*a.size := by
  obtain ⟨ids,c₁⟩ := ids_spec a.size
  have valid : Valid (key a a.size) (tabulate a.size ret).1 a.size 14 :=
    fun i _ => (key_spec a i pos).2
  obtain ⟨ok,c₂⟩ := group_spec valid
  have size : (tabulate a.size ret).1.size = a.size := by
    rw [← Array.length_toList,ids,List.length_range]
  rw [size] at c₂
  rw [ids] at ok
  have sz := ok.size
  rw [List.length_range] at sz
  refine ⟨⟨ok.offsets.size,sz,?_,?_⟩,by simp only [build,Cost.bind,Cost.size]; omega⟩
  · intro H lim
    simp only [build,Cost.bind,Cost.size,ok.offsets.atDigit _ lim,
      ok.offsets.atDigit H (by omega),sz]
    exact ⟨Buckets.offset_mono _ _ (Nat.le_succ H),
      (Buckets.offset_le _ _ _).trans (by rw [List.length_range])⟩
  · intro H hH lim
    refine (ok.slice lim).trans ?_
    exact List.filter_congr (fun i _ => key_match a hH (by omega) i)

theorem Listed.length (h : Listed a r) (hH : 0 < H) (bound : H+1 < a.size) :
    (members a H).length = load r.1 (H+1) - load r.1 H := by
  rw [← h.list H hH bound,Groups.slice,List.length_drop,List.length_take,
    Array.length_toList,min_eq_left (h.valid _ bound).2]

theorem Listed.item (h : Listed a r) (hH : 0 < H) (bound : H+1 < a.size)
    (i : ℕ) (hi : i < (members a H).length) :
    (members a H)[i]? = some (load r.2 (load r.1 H+i)) := by
  have len := h.length hH bound
  have lim := (h.valid _ bound).2
  rw [← h.list H hH bound,Groups.slice,List.getElem?_drop,List.getElem?_take,
    ite_eq_left (by omega),get_load _ _ (by omega)]

theorem mem_iff (a : Array Meta) (H i : ℕ) :
    i ∈ members a H ↔ i < a.size ∧ i%2 = 0 ∧
      ((Meta.readAt a i).kind = 3 ∨ (Meta.readAt a i).kind = 4) ∧ (Meta.readAt a i).shell = H := by
  simp [members,eligible]

end GMP.Shell.Closures
