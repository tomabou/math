import FastLDMI.Blocking.Preprocess
import FastLDMI.Blocking.Win

/-! Recover the two physical support masks. A root record address is
never added to the physical pair mask directly. Only the labels in
selected final exit payloads are returned. -/

namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}


open MM Emit

variable {w : ℕ} {axis : Axis (V T I R)} {L : List (Marked (V T I R))}
    {z : Stamp (V T I R)}

variable {B : Stock T I R K} {u : Family T I R K} {rr : Axis R} {j₀ : R}

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}

variable [DecidableEq K] {e : V T I R ≃ Fin w}
    {state : Roster T I R K} {Z : List (Stamp (V T I R))}
variable {tt : Axis T} {m : ℕ} {s₀ : LocalTable T I R K m}
variable {ii : Axis I} {q' : Layout T I R K (Deck.Addr m)}
    {gain goal : ℕ} {ε C₀ : ℝ} {g : Seed}

abbrev Solution (T I : Type) := Finset T × Finset I × ℕ

variable {U : Type}

def termOf : V T I R → List T
  | .inl i => [i]
  | _ => []

def readName (label : U → V T I R) (i : U) : Result (List T) :=
  match label i with
  | .inl j => ⟨[j],1+2+1+1+3⟩
  | _ => ⟨[],1+2+1⟩

def readTerms (tt : Axis T) (label : U → V T I R) (J : List U) :=
  let v := Seq.stitch (readName label) J
  let x := bitmap tt v.value
  (⟨x.value,2+v.cost+2+x.cost⟩ : Result (Finset T))

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] [Field K] [DecidableEq K]
    [Fintype T] [Fintype I] [Fintype R] in
theorem termLength (label : U → V T I R) (J : List U) :
    (J.flatMap (termOf ∘ label)).length ≤ J.length := by
  induction J with
  | nil => exact le_rfl
  | cons i J ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Function.comp_apply]
    cases label i <;> simp only [termOf,List.length_cons,List.length_nil]
    all_goals omega

omit [Field K] [DecidableEq K] [Fintype I] [Fintype R] in
theorem readTerms_spec [DecidableEq U] (tt : Axis T) (label : U → V T I R) (J : List U) :
    (readTerms tt label J).value = terminals label J.toFinset ∧
    (readTerms tt label J).cost ≤ 23+35*J.length+8*tt.len := by
  have a (i) : (readName label i).value = termOf (label i) ∧ (readName label i).cost ≤ 8 := by
    unfold readName
    cases label i <;> exact ⟨rfl,of_decide_eq_true rfl⟩
  obtain ⟨v,c⟩ := Seq.stitch_le (readName label) J (termOf ∘ label)
    (fun i => (a i).1) (fun i => (a i).2)
  obtain ⟨x,k⟩ := bitmap_spec tt (J.flatMap (termOf ∘ label))
  have t := termLength label J
  simp only [readTerms,v,x]
  refine ⟨?_,by omega⟩
  ext j
  have mem (i) : j ∈ termOf (label i) ↔ label i = root j := by
    cases label i <;> simp [termOf,root,eq_comm]
  simp [terminals,mem,root]

def readout (tt : Axis T) (ii : Axis I) (s : Detail T I R K m)
    (p : Root.Support (m+m+1) × ℕ) : Result (Solution T I) :=
  let j := readTerms tt s.label p.1.1
  let y := Blocking.Replay.collect s.exit s.out s.items p.1.2
  let q := bitmap ii y.value
  ⟨(j.value,q.value,p.2),3+3+j.cost+5+4+y.cost+2+q.cost+1+4⟩

private theorem feeBound {j y k w x i n a b c : ℕ}
    (l : j ≤ 23+35*x+8*w) (v : y ≤ 5*(1+a)*b+8*c) (r : k ≤ 16+8*i+8*c)
    (ht : x ≤ n) (hq : a ≤ n) (hc : c ≤ i) (p : 40 ≤ b) :
    3+3+j+5+4+y+2+k+1+4 ≤ 10*(1+n+w+i)*b := by
  nlinarith [Nat.mul_le_mul_right b hq,Nat.mul_le_mul_left w p,Nat.mul_le_mul_left i p,
    Nat.mul_le_mul_left n p]

omit [Field K] [DecidableEq K] [Fintype R] in
theorem readout_spec (tt : Axis T) (ii : Axis I) (s : Detail T I R K m)
    (p : Root.Support (m+m+1) × ℕ)
    (x : p.1.1.Nodup) (y : p.1.2.Nodup)
    (z : (Blocking.Replay.recover s.exit s.out s.items p.1.2).Nodup) :
    let v := readout tt ii s p
    v.value = (terminals s.label p.1.1.toFinset,
      (Blocking.Replay.recover s.exit s.out s.items p.1.2).toFinset,p.2) ∧
    v.cost ≤ 10*(1+(m+m+1)+tt.len+ii.len)*Sparse.Step.fee (m+m+1) := by
  obtain ⟨h,k⟩ := readTerms_spec tt s.label p.1.1
  obtain ⟨a,b⟩ := Blocking.Replay.collect_spec s.exit s.out s.items p.1.2
  obtain ⟨c,l⟩ := bitmap_spec ii (Blocking.Replay.recover s.exit s.out s.items p.1.2)
  have xt := List.toFinset_card_of_nodup x
  have yt := List.toFinset_card_of_nodup y
  have zt := List.toFinset_card_of_nodup z
  have x₀ : p.1.1.length ≤ m+m+1 := by rw [← xt]; simpa using card_le_univ p.1.1.toFinset
  have y₀ : p.1.2.length ≤ m+m+1 := by rw [← yt]; simpa using card_le_univ p.1.2.toFinset
  have z₀ : (Blocking.Replay.recover s.exit s.out s.items p.1.2).length ≤ ii.len :=
    by rw [← zt,ii.length_eq]; exact card_le_univ _
  simp only [readout,h,a,c]
  exact ⟨trivial,feeBound k b l x₀ y₀ z₀ (Sparse.fee_ge _)⟩

end
end FastLDMI.Blocking.Regions
