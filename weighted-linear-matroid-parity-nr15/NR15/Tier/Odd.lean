import NR15.Tier.Tags

/-!
O1 for both colors.  The same map on coordinates recovers the extra-test
coefficient and all ordinary responses, so no label-wise sign choices are
needed when testing independence.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Ordinary
open Matrix Set Sum NR53.Skew
variable {F B W Y : Type} [Field F] {w : Bool}
  {K : Matrix B W F} {f : B ⊕ W → F} {U : Set B} {q : Prop} {leg : Y → B ⊕ W}

def MonoTrial (w : Bool) (f : B ⊕ W → F) : Prop :=
  (w = false → ∀ b, f (inl b) = 0) ∧ (w = true → ∀ i, f (inr i) = 0)

def table (w : Bool) (K : Matrix B W F) (f : B ⊕ W → F) : Matrix (Rows B) (Option W) F :=
  Matrix.of fun
    | inl (inl b), some i => K b i
    | inl (inl b), none => if w then -f (inl b) else 0
    | inl (inr _), _ => 0
    | inr _, some i => if w then 0 else f (inr i)
    | inr _, none => 0

theorem table_real (w : Bool) (K : Matrix B W F) (f : B ⊕ W → F) (i j : B ⊕ W) :
    bipartite (table w K f) (real i) (real j) = bipartite K i j := by
  cases i <;> cases j <;> rfl

theorem table_entry (K : Matrix B W F) (h : MonoTrial w f) (i : B ⊕ W) :
    bipartite (table w K f) (entry w) (real i) = f i := by
  cases w <;> cases i <;> simp [bipartite, fromBlocks, entry, extra, real, eRow, table,
    h.1, h.2]

theorem table_odd (K : Matrix B W F) (h : MonoTrial w f) (leg : Y → B ⊕ W) :
    (bipartite (table w K f)).submatrix (label w leg) (label w leg) =
      border ((bipartite K).submatrix leg leg) (f ∘ leg) := by
  ext i j
  cases i with
  | none =>
    cases j with
    | none => cases w <;> rfl
    | some j => exact table_entry K h (leg j)
  | some i =>
    cases j with
    | some j => exact table_real w K f (leg i) (leg j)
    | none =>
      change bipartite (table w K f) (real (leg i)) (entry w) = -f (leg i)
      cases w <;> cases leg i <;> simp [bipartite, fromBlocks, entry, extra, real,
        eRow, table, h.1, h.2]

theorem valid_axes (allowed : q → w = true) (h : Valid U q leg w) :
    Function.Injective (label w leg) ∧ range (label w leg) = chosen (tag U q leg) := by
  obtain ⟨inj,rfl,eq⟩ := (valid_iff allowed).mp h
  rw [propext eq]
  exact ⟨label_inj _ inj, legal_axes _ _⟩

variable [Fintype B] [Fintype W] [DecidableEq B] [DecidableEq W]

def ordinary (w : Bool) (K : Matrix B W F) (f : B ⊕ W → F)
    (U : Set B) (q : Prop) (leg : Y → B ⊕ W) :=
  bipartite (data (table w K f) (tag U q leg))

omit [Fintype B] [Fintype W] in
theorem kill_d (w : Bool) (b : B) :
    lookup F (original (B := B) (W := W) w) (Pi.single (inl (dRow b)) 1) = 0 := by
  ext i
  change (Pi.single (inl (dRow b)) 1 : Axes B W → F) (original w i) = 0
  rcases i with _|(c|j) <;> cases w <;>
    simp [original, entry, extra, real, dRow, eRow]

omit [Fintype B] [Fintype W] in
theorem kill_star :
    lookup F (original (B := B) (W := W) true) (Pi.single (inl (extra B)) 1) = 0 := by
  ext i
  change (Pi.single (inl (extra B)) 1 : Axes B W → F) (original true i) = 0
  rcases i with _|(c|j) <;>
    simp [original, entry, extra, real, eRow]

variable [Fintype (Sel U q Y)] {z : Rows B ⊕ Sel U q Y → F}

def readOdd (F : Type) [Field F] (w : Bool) (U : Set B) (q : Prop)
    (leg : Y → B ⊕ W) [Fintype (Sel U q Y)] :=
  (lookup F (original w)).comp (project F (tag U q leg))

theorem invalid (bad : ¬Valid U q leg w)
    (h : Response F (nullspace (ordinary w K f U q leg)) z) :
    readOdd F w U q leg z = 0 := by
  rw [readOdd, LinearMap.comp_apply]
  by_cases inj : Function.Injective (tag U q leg)
  · by_cases hd : ∀ b, inl (dRow b) ∈ range (tag U q leg)
    · have fail : ¬(w = true → inl (extra B) ∈ range (tag U q leg)) :=
        fun hs => bad ⟨inj,hd,hs⟩
      obtain ⟨rfl,n⟩ := not_imp.mp fail
      apply missing (i := extra B) _ n h _ kill_star
      intro j
      cases j <;> rfl
    · obtain ⟨b,m⟩ := not_forall.mp hd
      exact missing (i := dRow b) (fun _ => rfl) m h _ (kill_d w b)
  · rw [duplicate inj h, map_zero]

variable [Fintype Y] {v : Option Y → F}

omit [Fintype B] [Fintype W] [Fintype (Sel U q Y)] in
theorem read_gather (w : Bool) (leg : Y → B ⊕ W) (v : Option Y → F) :
    lookup F (original w) (gather F (label w leg) v) = gather F (Option.map leg) v := by
  ext i
  change gather F (label w leg) v (original w i) = _
  rw [gather_at, gather_at]
  simp [label, (original_inj w).eq_iff]

theorem reduction (allowed : q → w = true) (good : Valid U q leg w) (mono : MonoTrial w f)
    (h : Response F (nullspace (ordinary w K f U q leg)) z)
    (g : Response F (nullspace (border ((bipartite K).submatrix leg leg) (f ∘ leg))) v) :
    ∃ t : F, t ≠ 0 ∧ readOdd F w U q leg z = t • gather F (Option.map leg) v := by
  obtain ⟨inj, eq⟩ := valid_axes allowed good
  rw [← table_odd K mono leg] at g
  obtain ⟨t, tn, ht⟩ := legal good.1 inj eq h g
  refine ⟨t, tn, ?_⟩
  rw [readOdd, LinearMap.comp_apply, ht, map_smul, read_gather]

end NR15.Tier.Ordinary
