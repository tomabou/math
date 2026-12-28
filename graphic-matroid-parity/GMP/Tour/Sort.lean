import GMP.Shell.Groups

/-!
# Sorting a short list of names from a larger universe

A least-significant-bit pass requires only two buckets. The run-time
bit count is supplied by the caller. Hence sorting a short list of cuts
or of translation endpoints incurs no initialization over the ambient
rank universe.
-/

namespace GMP.Tour.Order

open GMP.Cost GMP.Reduction GMP.Reduction.ArrayCode

def bitAt (key : Digit) (unit x : ℕ) :=
  Cost.bind (key x) fun k =>
  Cost.bind (Cost.div k unit) fun y =>
  Cost.mod y 2

abbrev State := ℕ × Array ℕ

def phase (key : Digit) (z : State) :=
  Cost.bind (Cost.mul z.1 2) fun u =>
  Cost.bind (ArrayCode.pass (bitAt key z.1) z.2 2) fun ys =>
  ret (u,ys)

def sort (key : Digit) (bits : ℕ) (xs : Array ℕ) :=
  Cost.bind (loop bits (fun _ => phase key) (1,xs)) fun z =>
  ret z.2

section Syntax

variable {F E : Type} [Field F] [DecidableEq F] {k : E → Digit}
  {bits : E → ℕ}

theorem readBit {u : E → ℕ} (hk : ReadDigit F k) (hu : View F u) :
    ReadDigit F (fun z => bitAt (k z) (u z)) := by
  unfold ReadDigit bitAt
  apply letExpr
  · exact hk
  apply letExpr
  · exact .idx .div (.snd .arg) (.comp (.fst (.fst .arg)) hu)
  certify_cost

theorem checkedPhase (hk : ReadDigit F k) :
    Checked F (fun z : ℕ × E × State => keep z.2.1 (phase (k z.2.1) z.2.2)) := by
  unfold phase
  apply letKeep
  · certify_cost
  let T := (ℕ × E × State) × ℕ
  have hd := readBit (E := T) (hk.focus (.fst (.snd (.fst .arg))))
    (.fst (.snd (.snd (.fst .arg))))
  have run := checkedPass hd (.snd (.snd (.snd (.fst .arg)))) (.lit .index 2)
  have mv : Move F (fun z : T × Array ℕ => (z.1.1.2.1,z.1.2,z.2)) := by certify_cost
  exact .pipe run (.value mv)

theorem checkedSort (hk : ReadDigit F k) (hb : View F bits) :
    Checked F (fun z : E × Array ℕ => keep z.1 (sort (k z.1) (bits z.1) z.2)) := by
  have run := checkedLoop (E := E) (S := State) (body := fun _ z => phase (k z))
    hb (checkedPhase hk)
  have init : Move F (fun z : E × Array ℕ => (z.1,1,z.2)) := by certify_cost
  exact .pipe (.input init run) (.value (.split .arg .snd))

end Syntax

theorem bitAt_eq (key : Digit) (unit x : ℕ) :
    bitAt key unit x = ((key x).1 / unit % 2,(key x).2+4) := by
  simp only [bitAt,Cost.bind,Cost.div,Cost.mod]

theorem arrays_pass {d : Digit} {xs : Array ℕ} {n c : ℕ}
    (valid : Valid d xs n c) (digit : ℕ → Fin n)
    (repr : ∀ x, (digit x).val = (d x).1) :
    (ArrayCode.pass d xs n).1.toList = (Radix.pass digit xs.toList).val := by
  rw [(pass_spec valid).1,Buckets.all,← range_map,List.flatMap_map,Radix.pass_eq]
  apply List.flatMap_congr
  intro i _
  simp only [Buckets.bucket]
  apply List.filter_congr
  intro x _
  simp [← repr,Fin.ext_iff]

theorem bit_order {x y u : ℕ} (pos : 0 < u)
    (le : x/u%2 < y/u%2 ∨ x/u%2 = y/u%2 ∧ x%u ≤ y%u) :
    x%(u*2) ≤ y%(u*2) := by
  rw [Nat.mod_mul,Nat.mod_mul]
  rcases le with lt|⟨eq,le⟩
  · have z : x/u%2 = 0 := by omega
    have o : y/u%2 = 1 := by omega
    rw [z,o,Nat.mul_zero,Nat.mul_one]
    have := Nat.mod_lt x pos
    omega
  rw [eq]
  exact Nat.add_le_add_right le _

def Sorted (key : Digit) (bits : ℕ) (xs : List ℕ) (z : State) :=
  z.1 = 2^bits ∧ z.2.toList.Perm xs ∧
  z.2.toList.Pairwise (fun x y => (key x).1 % z.1 ≤ (key y).1 % z.1)

variable {key : Digit} {xs : Array ℕ} {c : ℕ}

theorem phase_spec (price : ∀ x ∈ xs.toList, (key x).2 ≤ c)
    (i) (z) (h : Sorted key i xs.toList z) :
    Sorted key (i+1) xs.toList (phase key z).1 ∧
    (phase key z).2 ≤ 40+xs.size*(2*c+34) := by
  let d := bitAt key z.1
  let digit := fun x => (⟨(key x).1 / z.1 % 2,by omega⟩ : Fin 2)
  have valid : Valid d z.2 2 (c+4) := by
    intro x hx
    have hp := price x (h.2.1.mem_iff.mp hx)
    rw [show d x = _ from bitAt_eq key z.1 x]
    exact ⟨by dsimp; omega,by dsimp; omega⟩
  have repr (x) : (digit x).val = (d x).1 := by
    simp only [d,bitAt_eq,digit]
  have arr := arrays_pass valid digit repr
  have after := (Radix.pass_perm digit z.2.toList).trans h.2.1
  have le := Radix.pass_order digit h.2.2
  have oldSize := h.2.1.length_eq
  simp only [Array.length_toList] at oldSize
  have bound := (pass_spec valid).2
  rw [oldSize,show 2*(c+4)+26 = 2*c+34 by omega] at bound
  have pos : 0 < z.1 := by rw [h.1]; positivity
  change Sorted key (i+1) xs.toList (z.1*2,(ArrayCode.pass d z.2 2).1) ∧
    1+((ArrayCode.pass d z.2 2).2+0+1)+1 ≤ _
  refine ⟨⟨by dsimp; rw [h.1,pow_succ],arr.symm ▸ after,?_⟩,by omega⟩
  simp only [arr]
  apply le.imp
  intro x y hxy
  apply bit_order pos
  rcases hxy with lt|⟨eq,rest⟩
  · exact Or.inl lt
  exact Or.inr ⟨congrArg Fin.val eq,rest⟩

theorem sort_spec {bits : ℕ} (price : ∀ x ∈ xs.toList, (key x).2 ≤ c)
    (fits : ∀ x ∈ xs.toList, (key x).1 < 2^bits) :
    let z := sort key bits xs
    z.1.toList.Perm xs.toList ∧
    z.1.toList.Pairwise (fun x y => (key x).1 ≤ (key y).1) ∧
    z.2 ≤ 2+bits*(42+xs.size*(2*c+34)) := by
  have init : Sorted key 0 xs.toList (1,xs) := by
    refine ⟨rfl,List.Perm.refl _,?_⟩
    apply List.pairwise_of_forall
    intro x y
    change (key x).1 % 1 ≤ (key y).1 % 1
    rw [Nat.mod_one,Nat.mod_one]
  obtain ⟨ok,cost⟩ := loop_bound (n := bits) (body := fun _ => phase key)
    (fun i => Sorted key i xs.toList) init (fun i _ => phase_spec price i)
  rw [show 40+xs.size*(2*c+34)+2 = 42+xs.size*(2*c+34) by omega] at cost
  refine ⟨ok.2.1,?_,by simp only [sort,Cost.bind,ret]; omega⟩
  apply ok.2.2.imp_of_mem
  intro x y hx hy le
  rw [ok.1,Nat.mod_eq_of_lt (fits _ (ok.2.1.mem_iff.mp hx)),
    Nat.mod_eq_of_lt (fits _ (ok.2.1.mem_iff.mp hy))] at le
  exact le

end GMP.Tour.Order
