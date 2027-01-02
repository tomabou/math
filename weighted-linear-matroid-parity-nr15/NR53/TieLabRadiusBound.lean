import NR53.TieLabRadiusLedger
import NR53.LapwingWatchIssue
import NR53.TieLabNear
import NR53.RescanPrivate

/-! Recognize a rival using only a chosen set of exposed owners. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open Matrix Finset Module Skew Crop NR53.Branched Wedge.Recover
open scoped Classical symmDiff
variable {F V : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V]
  {n m t r p h : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {S T : Selection r} {J K J₀ J₁ : Selection p}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {τ' : Reprice.Task (Ordinary.Name p T) t}
  {D D' : V → Act F n} {c : Upper (Fin m)} {c' : Upper (Fin t)}
  {root ρ φ : Fin m → Fin m} {π χ q q' : Fin m → ℤ}
  {Q Q' : FamilyOut F (Fin m)} {β : Spin.Structure (Fin m)}
  {B₀ B₁ E : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {M N H : Form F (Fin m → F)}
  {Z W : List (Fin m)} {y : Ext F (Fin m → F)} {a b : ℤ}
  {G : Ext F (Fin t → F) ≃ₗ[F] Ext F (Fin t → F)}
variable {o : Atlas F V n r p}
open Skew.Hubs Front Phys NR53.Branched.Rescan.Period Recovery.Extract
variable {I G₀ : Type} [Fintype I] {W₀ : Family F (Fin m) I}
  {R : Hubs W₀ G₀} {x : Cabinet F} {P : G₀ → FamilyOut F (Fin m)}
  {g₀ : Fin m → Prop} {l : Ordinary.Answer}
open Wedge.Spin.RangeTest
variable {S₀ G₁ : Set G₀} {L₁ : Set (Fin m)}

theorem Atlas.Sound.achieve (u : o.Sound A w L J τ e D c root ρ π q χ Q B₀ M)
    (ref : 2 * cost w J₀ = 2 * cost w J + o.offset D)
    (st : Stacked R x P) (par : Parallel Q (Join P S₀))
    (f : matrixForm W₀.form = M) (b : Stock.axisPrice m x = q)
    (v : Tight A w L J₀ S K T) (part : UnionOf c.full (zone R G₁))
    (hide : c.hidden ⊆ zone R G₁)
    (keys : Restart.Witness.Restricted (Branched.layout τ) (zone R G₁) (J ∆ K)) :
    Achievable (startHubs R x.1.1) (S₀ ∩ G₁) (Restart.Units τ) T := by
  obtain ⟨_,_,_,_,_,_,_,s⟩ := u.dictionary
  exact Restart.Witness.principal st par u.legal s.valid f b (u.probe ref v part hide keys)

/-! Both real legs belong to one restored top owner. -/
section
variable {i : Fin p}

theorem paired_root (u : β.Pairs (Restart.eitherWay τ))
    (h : (Branched.layout τ).leg (i,false) ∈ β.zone) :
    β.together ((Branched.layout τ).leg (i,false)) ((Branched.layout τ).leg (i,true)) := by
  induction β with
  | void => exact h.elim
  | pair a b =>
    rcases (show Restart.eitherWay τ a b from u) with ⟨k,rfl,rfl⟩|⟨k,rfl,rfl⟩
    · have e : i = k := by
        rcases (show (Branched.layout τ).leg (i,false) = (Branched.layout τ).leg (k,true) ∨
          (Branched.layout τ).leg (i,false) = (Branched.layout τ).leg (k,false) from h) with t|t <;>
          exact congrArg Prod.fst ((Branched.layout τ).pair t)
      subst k
      exact ⟨.inr rfl,.inl rfl⟩
    have e : i = k := by
      rcases (show (Branched.layout τ).leg (i,false) = (Branched.layout τ).leg (k,false) ∨
        (Branched.layout τ).leg (i,false) = (Branched.layout τ).leg (k,true) from h) with t|t <;>
        exact congrArg Prod.fst ((Branched.layout τ).pair t)
    subst k
    exact ⟨.inl rfl,.inr rfl⟩
  | merge _ _ a b => exact Or.imp (a u.1) (b u.2) h
  | stretchBy _ _ a => exact Spin.Structure.member (a u h)

end

/-! Replacing a virtual site preserves the upper relation between roots. -/
section
variable {Γ : V → Spin.Structure (Fin m)} {S₁ : Finset V} {i j : Fin m}

theorem Filled.together (u : Filled Γ c β S₁) (h : β.together i j) : c.full.together i j := by
  induction u with
  | real => exact h
  | @cut l a g e =>
    change i ∈ a.zone ∧ j ∈ a.zone
    rw [e]
    exact h
  | merge _ _ _ a b => exact Or.imp a b h
  | @rise l c β S u a =>
    change i ∈ c.zone ∧ j ∈ c.zone
    rw [u.zone]
    exact h

end

/-! All hidden legs at one site share a single exposed owner. -/
section
variable {i j : Fin m} {fee : ℤ}

theorem site_together (u : c.Site fee β) (h : i ∈ β.zone) (k : j ∈ β.zone) :
    c.full.together i j := by
  induction c with
  | real => exact u.elim
  | cut => obtain ⟨_,rfl⟩ := u;exact ⟨h,k⟩
  | merge _ _ a b => exact Or.imp a b u
  | rise _ _ a => exact Spin.Structure.member (a u)

end

/-! Read pairedness from the certified dictionary on the present stock. -/
theorem Atlas.Sound.paired (u : o.Sound A w L J τ e D c root ρ π q χ Q B₀ M)
    (i : Fin p) :
    c.full.together ((Branched.layout τ).leg (i,false))
      ((Branched.layout τ).leg (i,true)) := by
  obtain ⟨_,_,_,_,a,b,_⟩ := u.dictionary
  apply a.together
  apply paired_root b
  rw [← a.zone,u.names.zone]
  exact ⟨_,rfl⟩

/-! Each hidden cut contributes at most one exposed owner. -/
theorem Atlas.Sound.hidden_owners (u : o.Sound A w L J τ e D c root ρ π q χ Q B₀ M)
    (same : ∀ i j, c.full.together i j → R.ofAxis i = R.ofAxis j) :
    ∃ G : Finset G₀, G.card ≤ Fintype.card V ∧ c.hidden ⊆ zone R (↑G) := by
  have select (g : V) : ∃ i : Fin m, ∀ j, e j ∈ o.base.area g → R.ofAxis j = R.ofAxis i := by
    obtain ⟨l,α,h,t⟩ := u.synced.hit g
    obtain ⟨i,k,_⟩ := t.home
    exact ⟨i,fun j a => same _ _ (site_together h ((t.zone j).mp a) k)⟩
  choose pin hp using select
  refine ⟨univ.image (fun g => R.ofAxis (pin g)),card_image_le.trans (le_of_eq card_univ),?_⟩
  intro i b
  obtain ⟨g,d⟩ := u.synced.all i b
  exact mem_image.mpr ⟨g,mem_univ _,(hp g _ d).symm⟩

/-! Collect owners only for differing visible labels and hidden sites. -/
section
open NR53.Interval

theorem Atlas.Sound.select (u : o.Sound A w L J τ e D c root ρ π q χ Q B₀ M)
    (same : ∀ i j, c.full.together i j → R.ofAxis i = R.ofAxis j)
    (visible : J ∩ o.visible = J₀ ∩ o.visible) (K : Selection p) :
    ∃ G : Finset G₀, G.card ≤ mismatch J₀ K o.visible + Fintype.card V ∧
      c.hidden ⊆ zone R (↑G) ∧
      Restart.Witness.Restricted (Branched.layout τ) (zone R (↑G)) (J ∆ K) := by
  let y := (J ∩ o.visible) ∆ (K ∩ o.visible)
  let leg := fun i : Fin p => (Branched.layout τ).leg (i,false)
  let f := fun i => R.ofAxis (leg i)
  obtain ⟨B,t,d⟩ := u.hidden_owners same
  have l : y.card = mismatch J₀ K o.visible := by
    unfold y mismatch
    rw [visible,card_diff]
  refine ⟨y.image f ∪ B,(card_union_le ..).trans
    (Nat.add_le_add (card_image_le.trans l.le) t),fun i m => mem_union_right _ (d m),?_⟩
  intro i b k
  have g : R.ofAxis (leg i) ∈ y.image f ∪ B := by
    by_cases h : i ∈ o.visible
    · refine mem_union_left _ (mem_image_of_mem f ?_)
      simpa only [y,mem_symmDiff,mem_inter,h,and_true] using b
    exact mem_union_right _ (d (Classical.byContradiction fun v => h (u.visible_iff.mpr v)))
  cases k
  · exact g
  change R.ofAxis ((Branched.layout τ).leg (i,true)) ∈ y.image f ∪ B
  exact (same _ _ (u.paired i)) ▸
    (show R.ofAxis ((Branched.layout τ).leg (i,false)) ∈ y.image f ∪ B from g)

/-! A projected challenge uses at most one owner per such label or site. -/
theorem Atlas.Sound.owner_test (u : o.Sound A w L J τ e D c root ρ π q χ Q B₀ M)
    (ref : 2 * cost w J₀ = 2 * cost w J + o.offset D)
    (st : Stacked R x P) (par : Parallel Q (Join P S₀))
    (f : matrixForm W₀.form = M) (b : Stock.axisPrice m x = q)
    (same : ∀ i j, c.full.together i j → Wedge.home R i = Wedge.home R j)
    (visible : J ∩ o.visible = J₀ ∩ o.visible) (v : Tight A w L J₀ S K T) :
    ∃ G : Finset G₀, G.card ≤ mismatch J₀ K o.visible + Fintype.card V ∧
      Achievable (startHubs R x.1.1) (S₀ ∩ ↑G) (Restart.Units τ) T := by
  have eq (i j) (h : c.full.together i j) : R.ofAxis i = R.ofAxis j :=
    (home_iff ..).mp (same i j h)
  obtain ⟨G,a,h,k⟩ := u.select eq visible K
  refine ⟨G,a,u.achieve ref st par f b v ?_ h k⟩
  intro i j w t
  change R.ofAxis j ∈ G
  exact (eq i j w) ▸ (show R.ofAxis i ∈ G from t)

/-! Restrict a challenge to visible labels and account separately for private labels. -/
theorem screen_diff {E₀ Vp : Selection p} (cover : ∀ i, i ∈ E₀ ∨ i ∈ Vp)
    (J K U₀ : Selection p) :
    mismatch J K U₀ ≤ mismatch J K (E₀ ∩ U₀) + mismatch J K Vp := by
  rw [mismatch,mismatch,mismatch,← card_diff,← card_diff,← card_diff]
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i h
  have := cover i
  simp only [mem_symmDiff,mem_inter,mem_union] at h ⊢
  tauto

end

/-! Read a short terminal replacement in the exposed problem. -/
section
open NR53.Interval NR53.Branched.Rescan Substitute.Pool Ordinary Packing
variable {gate : Fin m → Fin m} {lab : Mem ℕ} {opt : ℕ × ℕ × Bool}
  {E₀ Vp : Selection p} {bound₀ : ℕ}

theorem Atlas.Sound.nearby {τ : Reprice.Task (Ordinary.Name p (chosen r l.2)) m}
    (u : o.Sound A w L J τ e D c root ρ π q χ Q B₀ M)
    (ref : 2 * cost w J₀ = 2 * cost w J + o.offset D)
    (st : Stacked R x P) (par : Parallel Q (Join P (others R g₀)))
    (f : matrixForm W₀.form = M) (b : Stock.axisPrice m x = q)
    (same : ∀ i j, c.full.together i j → Wedge.home R i = Wedge.home R j)
    (visible : J ∩ o.visible = J₀ ∩ o.visible)
    (req : Stock.Entrance (startHubs R x.1.1) x g₀ gate r l (Restart.Units τ) lab opt)
    (v : Tight A w L J₀ (chosen r l.2) K T) :
    (Packing.compact (litData x.1.1)).Nearby T.card
      (4*(mismatch J₀ K o.visible + Fintype.card V)) := by
  obtain ⟨G,d,a⟩ := u.owner_test ref st par f b same visible v
  obtain ⟨Y,h,k,i⟩ := Renew.terminal_near (Y:=x.1.1) (s:=l) (G:=G)
    req.display req.thin req.tips req.gates req.cover req.sides req.saved v.sub a
  exact ⟨Y,h,k,i.trans (Nat.mul_le_mul_left _ d)⟩

/-! Recover the full radius bound for a solver invocation inside a period. -/
theorem Atlas.Sound.radius {τ : Reprice.Task (Ordinary.Name p (chosen r l.2)) m}
    (u : o.Sound A w L J τ e D c root ρ π q χ Q B₀ M)
    (ref : 2 * cost w J₀ = 2 * cost w J + o.offset D)
    (st : Stacked R x P) (par : Parallel Q (Join P (others R g₀)))
    (f : matrixForm W₀.form = M) (b : Stock.axisPrice m x = q)
    (same : ∀ i j, c.full.together i j → Wedge.home R i = Wedge.home R j)
    (visible : J ∩ o.visible = J₀ ∩ o.visible)
    (req : Stock.Entrance (startHubs R x.1.1) x g₀ gate r l (Restart.Units τ) lab opt)
    (feas : Feasible A w L J₀ (chosen r l.2)) (cover : ∀ i, i ∈ E₀ ∨ i ∈ Vp)
    (ctl : Controlled A Vp) (bound : Fintype.card V ≤ 4*bound₀) :
    Radius A w L J₀ (chosen r l.2) (Packing.compact (litData x.1.1)) (E₀ ∩ o.visible) bound₀ := by
  intro K T v
  obtain ⟨Y,h,k,i⟩ := u.nearby ref st par f b same visible req v
  have c := screen_diff cover J₀ K o.visible
  have d := ctl _ _ _ _ feas.basis v.basis v.sub
  exact ⟨Y,h,k,i.trans (Nat.mul_le_mul_left _ (Nat.add_le_add
    (c.trans (Nat.add_le_add_left d _)) bound))⟩

end

end NR53.Wedge.Spin.Deferred.Ledger
