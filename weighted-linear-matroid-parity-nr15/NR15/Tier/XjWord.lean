import NR15.Tier.XhClean
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Coat
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical Packing
open Phys.Bands Wedge.Spin.Fold Phys.Reader Branched Branched.Reduce
open Postorder Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {n m k l o d t : ℕ}
  {κ κ' : Replace.Packet F} {lit : Mem Bool} {γ : Fin n → Bool}
  {x : Postorder.Job F} {δ : Postorder.Split.Table}
  {ys xs : List (Slip F (Fin n))} {a b c : Slip F (Fin n)}
  {v w : Stamp n} {L : Set (Fin n)} {i j : Fin n}

variable {S : Set (Stamp n)} {z : Fin n → F}
  {a₀ : Slip F (Fin n)} {d₀ : ℤ}


/-- A support and its current pivot for each unit of stack height. -/
def pulses (i : Fin n) : List (Slip F (Fin n)) → List (Stamp n)
  | [] => []
  | a :: xs => pulses i xs ++
      if i ∈ a.domain then List.replicate a.width.toNat (Bands.stamp a) else []

def Upright (a : Slip F (Fin n)) := 0 < a.width ∧ a.values a.center = 1
def Sound (xs : List (Slip F (Fin n))) := ∀ a ∈ xs, Upright a

theorem sound_join (p : Upright a) (q : Upright b) (g : Joins a b) :
    Upright (Fold.joined a b) := by
  have t : a.values b.center = 1 := g.1 ▸ p.2
  exact ⟨add_pos q.1 p.1,Fold.unit q.2 t⟩

theorem sound_tail (p : Sound (a::xs)) : Sound xs :=
  fun _ h => p _ (List.mem_cons_of_mem _ h)

theorem sound_fold (t : Sound xs) : Sound (Fold.fold xs) := by
  induction xs with
  | nil => exact t
  | cons a xs ih =>
    have u := ih (sound_tail t)
    have p := t a (List.mem_cons_self ..)
    rw [Fold.fold]
    cases s : Fold.fold xs with
    | nil => simpa [Fold.insert,Sound] using p
    | cons b ys =>
      rw [s] at u
      rw [Fold.insert]
      split
      next g =>
        intro c h
        rcases List.mem_cons.mp h with rfl|v
        · exact sound_join p (u b (List.mem_cons_self ..)) g
        exact sound_tail u _ v
      intro c h
      rcases List.mem_cons.mp h with rfl|v
      · exact p
      exact u _ v

theorem fused (p : Upright a) (q : Upright b) (g : Joins a b) :
    pulses i (Fold.joined a b::xs) = pulses i (a::b::xs) := by
  have t : (b.width + a.width).toNat = b.width.toNat + a.width.toNat := by
    have := p.1;have := q.1;omega
  simp only [pulses,Bands.stamp,Fold.joined,g.1,g.2,t,List.append_assoc]
  split
  · exact congrArg _ (List.replicate_add ..)
  simp

theorem pulse_fold (t : Sound xs) : pulses i (Fold.fold xs) = pulses i xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have u := sound_fold (sound_tail t)
    have p := t a (List.mem_cons_self ..)
    have q := ih (sound_tail t)
    rw [Fold.fold]
    cases s : Fold.fold xs with
    | nil => rw [s] at q; rw [Fold.insert,pulses,q,pulses]
    | cons b ys =>
      rw [s] at u q
      rw [Fold.insert]
      split
      next g => rw [fused p (u b (List.mem_cons_self ..)) g,pulses,q,pulses]
      rw [pulses,q,pulses]

theorem pulse_broad (p : ∀ a ∈ xs, i ∈ a.domain → ¬Tiny a.domain) :
    pulses i (broad xs) = pulses i xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have q := ih (fun _ h => p _ (List.mem_cons_of_mem _ h))
    rw [broad,List.filter_cons]
    unfold broad at q
    split
    · rw [pulses,pulses,q]
    next b =>
      have v : Tiny a.domain := by simpa [Fold.tiny] using b
      rw [q,pulses,ite_eq_right (fun r => p a (List.mem_cons_self ..) r v),List.append_nil]

end NR15.Coat
