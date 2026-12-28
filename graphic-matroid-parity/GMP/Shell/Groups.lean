import GMP.Shell.Position
import GMP.Reduction.Array.Tabulate
import GMP.Reduction.Array.CheckPass

/-!
# Stable groups with a directory of starting indices

A group is stored as a contiguous interval of a single scalar array.
We compute immutable offsets and a separate set of write cursors. This
allows direct lookups in the final list without copying an array.
-/

namespace GMP.Shell

open GMP.Cost GMP.Reduction.ArrayCode

abbrev Groups := Array ℕ × Array ℕ

def group (d : Digit) (xs : Array ℕ) (n : ℕ) : Run Groups :=
  Cost.bind (histogram d xs n) fun counts =>
  Cost.bind (prefixScan n counts) fun offsets =>
  Cost.bind (pass d xs n) fun ids =>
  ret (offsets,ids)

section Syntax

variable {E F : Type} [Field F] [DecidableEq F] {d : E → Digit} {src : E → Array ℕ}
    {n : E → ℕ}

theorem checkedGroup (hd : ReadDigit F d) (hs : View F src) (hn : View F n) :
    Checked F (fun x => keep x (group (d x) (src x) (n x))) := by
  have first := checkedHistogram hd hs hn
  have second := checkedPrefix hn
  have third := checkedPass (E := E × Array ℕ) (hd.focus (.fst .arg))
    (.comp (.fst .arg) hs) (.comp (.fst .arg) hn)
  exact .pipe first (.pipe second (.pipe third (.value .assoc)))

theorem checkedIds {m : E → ℕ} (hm : View F m) :
    Checked F (fun x => keep x (tabulate (m x) ret)) :=
  checkedTabulate (Expr.value .index (.snd .arg)) hm

end Syntax

theorem ids_spec (m : ℕ) :
    (tabulate m ret).1.toList = List.range m ∧ (tabulate m ret).2 ≤ 3+7*m := by
  have h := tabulate_list (xs := List.range m) (n := m) (c := 0) ret
    (by simp) (by intro i hi; simp [hi,ret]) (fun _ _ => le_rfl)
  exact ⟨h.1,by simpa [Nat.mul_comm] using h.2⟩

structure Grouped (d : Digit) (xs : List ℕ) (n : ℕ) (r : Groups) : Prop where
  valid : ∀ x ∈ xs, (d x).1 < n
  offsets : Offsets d xs n r.1
  items : r.2.toList = Buckets.all d xs n

theorem group_spec {d : Digit} {xs : Array ℕ} {n c : ℕ} (h : Valid d xs n c) :
    Grouped d xs.toList n (group d xs n).1 ∧
    (group d xs n).2 ≤ 25 + 22*n + xs.size*(3*c+36) := by
  obtain ⟨hc,c₁⟩ := histogram_spec h
  obtain ⟨ho,c₂⟩ := prefix_spec hc
  obtain ⟨hs,c₃⟩ := pass_spec h
  refine ⟨⟨fun _ mem => (h _ mem).1,ho,hs⟩,?_⟩
  simp only [group,Cost.bind,ret]
  rw [show 3*c+36 = (c+10)+(2*c+26) by omega,Nat.mul_add xs.size (c+10)]
  omega

namespace Groups

def slice (r : Groups) (j : ℕ) :=
  (r.2.toList.take (load r.1 (j+1))).drop (load r.1 j)

end Groups

namespace Grouped

variable {d : Digit} {xs : List ℕ} {n i j p : ℕ} {r : Groups}

theorem size (h : Grouped d xs n r) : r.2.size = xs.length := by
  rw [← Array.length_toList,h.items,Buckets.all_length,Buckets.offset_top d xs h.valid]

theorem take_eq (d : Digit) (xs : List ℕ) (le : i ≤ n) :
    (Buckets.all d xs n).take (Buckets.offset d xs i) = Buckets.all d xs i := by
  induction n, le using Nat.le_induction with
  | base => rw [← Buckets.all_length,List.take_length]
  | succ j le ih =>
    rw [Buckets.all_succ,List.take_append_of_le_length,ih]
    rw [Buckets.all_length]
    exact Buckets.offset_mono d xs le

theorem slice (h : Grouped d xs n r) (hj : j+1 < n) :
    Groups.slice r j = Buckets.bucket d xs j := by
  rw [Groups.slice,h.offsets.atDigit _ hj,h.offsets.atDigit j (by omega),h.items,
    take_eq d xs hj.le,Buckets.all_succ,← Buckets.all_length,List.drop_left]

theorem slot (h : Grouped d xs n r) (_hj : j < n) (hp : p < (Buckets.bucket d xs j).length) :
    (d (load r.2 (Buckets.offset d xs j+p))).1 = j := by
  let i := Buckets.offset d xs j+p
  have hi : i < xs.length := Buckets.slot_lt d xs hp
  obtain ⟨j',hj',p',hp',eq,atI⟩ := Buckets.locate d xs (n := n) (j := i)
    (by rw [Buckets.offset_top d xs h.valid]; exact hi)
  have same : j = j' := by
    by_contra ne
    exact Buckets.slot_ne d xs ne hp hp' eq
  subst j'
  have entry : (Buckets.bucket d xs j)[p']? = some (load r.2 i) := by
    rw [← atI,← h.items,get_load _ _ (by rw [h.size]; exact hi)]
  have mem := List.mem_of_getElem? entry
  exact beq_iff_eq.mp (List.mem_filter.mp mem).2

theorem locate (h : Grouped d xs n r) (hi : i < xs.length) :
    let j := (d (load r.2 i)).1
    j < n ∧ Buckets.offset d xs j ≤ i ∧
      i < Buckets.offset d xs j + (Buckets.bucket d xs j).length := by
  obtain ⟨j,hj,p,hp,eq,_⟩ := Buckets.locate d xs (n := n) (j := i)
    (by rw [Buckets.offset_top d xs h.valid]; exact hi)
  subst i
  simp only [h.slot hj hp]
  omega

end Grouped

end GMP.Shell
