module

public import Delta.Machine

/-!
An extension to completely unbounded signed weights using only two finite
trees for a fixed ground set. If the input size already pays for testing
every subset, elimination and the usual signed comparison suffice. This
avoids any infinite advice indexed by the size of the actual input.
-/
@[expose] public section

namespace Delta
namespace Exhaustive
open Matrix Finset View Accounting SplitField Seed
open scoped symmDiff
noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E] {F W : Type*} [Field F]
    {Γ : View W F} {A : W → Matrix E E F}

/-- One principal minor, including the empty minor. -/
theorem minor (ha : Γ.Mat A) (U : Finset E) :
    Plan raw Γ (44*box (Fintype.card E)) fun Δ =>
      Knows Δ (fun w => (principal (A w) U).det ≠ 0) := by
  let e := (Fintype.equivFin U).symm
  have h : Γ.Mat fun w => principal (A w) U := ha.sub _ _
  have z := unit_test (h.sub e e)
  have he (w) : IsUnit ((principal (A w) U).submatrix e e) ↔ (principal (A w) U).det ≠ 0 := by
    rw [isUnit_iff_isUnit_det,det_submatrix_equiv_self,isUnit_iff_ne_zero]
  simp only [he] at z
  exact z.weaken (by unfold box; gcongr; rw [Fintype.card_coe]; exact card_le_univ _)

def checks (n : ℕ) := 2^n * (44*box n+44*box n)

def threshold (n : ℕ) := 4*n + (5*checks n + (2*n+4 + (10*n+8)*2^n))

def All (I : Input E F) (xs : List (Reply E)) :=
  xs.length = 2^(Fintype.card E) ∧ (∀ y ∈ xs, I.Sound y) ∧
  ∀ Z, I.Feas Z → some Z ∈ xs

theorem inspect (I : W → Input E F) (S T : Finset E)
    (ha : Γ.Mat fun w => (I w).A) (hb : Γ.Mat fun w => (I w).B)
    (eq : ∀ w, (I w).S = S ∧ (I w).T = T) :
    Plan raw Γ (checks (Fintype.card E)) fun Δ =>
      ∃ xs, ∀ w, Δ.live w → All (I w) xs := by
  let P := fun (Z : Finset E) (Δ : View W F) => Knows Δ fun w => (I w).Feas Z
  have test (Z) : Plan raw Γ (44*box (Fintype.card E)+44*box (Fintype.card E)) (P Z) := by
    refine ((minor ha (Z ∆ S)).both (minor hb (Z ∆ T))
      (fun _ _ d a => a.mono d) (fun _ _ d b => b.mono d)).post ?_
    intro Δ _ h
    have he (w) : (I w).Feas Z ↔ (principal (I w).A (Z ∆ S)).det ≠ 0 ∧
        (principal (I w).B (Z ∆ T)).det ≠ 0 := by rw [Input.Feas,(eq w).1,(eq w).2]
    rcases h with ⟨a|a,b|b⟩
    · exact .inl fun w hw => (he w).mpr ⟨a w hw,b w hw⟩
    · exact .inr fun w hw f => b w hw ((he w).mp f).2
    · exact .inr fun w hw f => a w hw ((he w).mp f).1
    · exact .inr fun w hw f => a w hw ((he w).mp f).1
  have z := Plan.uniform (P := P) (fun _ _ _ d h => h.mono d) test
  rw [Fintype.card_finset] at z
  refine z.post ?_
  intro Δ _ h
  have bit (Z) : ∃ b : Bool, ∀ w, Δ.live w → (b = true ↔ (I w).Feas Z) := by
    rcases h Z with yes|no
    · exact ⟨true,fun w hw => iff_of_true rfl (yes w hw)⟩
    · exact ⟨false,fun w hw => iff_of_false Bool.false_ne_true (no w hw)⟩
  choose f hf using bit
  refine ⟨univ.toList.map (fun Z => if f Z then some Z else none),fun w hw => ?_⟩
  refine ⟨by simp [Fintype.card_finset],?_,?_⟩
  · intro y hy
    obtain ⟨Z,_,rfl⟩ := List.mem_map.mp hy
    split
    · next b => rintro Y e; cases e; exact (hf Z w hw).mp b
    · exact fun _ e => nomatch e
  · intro Z hz
    exact List.mem_map.mpr ⟨Z,by simp,ite_eq_left ((hf Z w hw).mpr hz)⟩

theorem twists (E J : Type) [Fintype E] [DecidableEq E] :
    ∃ g : Gate E J (Finset E × Finset E), ∀ b x,
      (g.run b x).value = (b.S,b.T) ∧ (g.run b x).cost ≤ 4*Fintype.card E := by
  let read := fun i : E => (Gate.read (E := E) (J := J) (.left i)).bind fun a =>
    (Gate.read (.right i)).bind fun b => .done (a,b)
  obtain ⟨g,h⟩ := Gate.gather read (fun b _ i => (decide (i ∈ b.S),decide (i ∈ b.T)))
    (fun _ _ => 4) (fun _ => True) (by
      intros; simp [read,Gate.bind_run,Gate.read_run,Timed.bind,Gate.run,Timed.ret,Question.get])
  refine ⟨g.bind fun y => .done (univ.filter fun i => (y i).1,univ.filter fun i => (y i).2),?_⟩
  intro b x
  have r := h b x trivial
  have eq (S : Finset E) : (univ.filter fun i => decide (i ∈ S)) = S := by ext; simp
  rw [Gate.bind_run]
  simp only [Timed.bind,Gate.run,Timed.ret,r.1,eq,Nat.add_zero,true_and]
  simpa [mul_comm] using r.2

variable [DecidableEq F]

theorem candidates (F : Type*) [Field F] [DecidableEq F] (S T : Finset E) :
    ∃ c : Arithmetic E, ∀ I : Input E F, I.S = S → I.T = T →
      All I (c.run I.data).value ∧ (c.run I.data).cost ≤ 5*checks (Fintype.card E) := by
  let X := {I : Input E F // I.S = S ∧ I.T = T}
  let input := fun w : X => w.val.data
  let Γ := Plan.initial input
  have z := inspect (Γ := Γ) (fun w : X => w.val) S T
    (fun i j => Γ.read ⟨(true,i,j),rfl⟩) (fun i j => Γ.read ⟨(false,i,j),rfl⟩)
    (fun w => w.property)
  obtain ⟨c,hc⟩ := z.extract (fun w => All w.val) (fun _ => id)
  exact ⟨c,fun I h k => hc ⟨I,h,k⟩⟩

omit [DecidableEq F] in
theorem All.opt {I : Input E F} {xs : List (Reply E)} (h : All I xs) :
    I.Sound (finish I.w xs).value ∧ I.Success (finish I.w xs).value ∧
      (finish I.w xs).cost ≤ 2*Fintype.card E+4 + (10*Fintype.card E+8)*2^Fintype.card E := by
  obtain ⟨w,c⟩ := finish_spec I xs
  have s := w.sound h.2.1
  refine ⟨s,?_,by rw [← h.1]; exact c⟩
  by_cases hz : ∃ Z, I.Feas Z
  · obtain ⟨U,hu,_⟩ := I.minimal_exists hz
    have opt := (I.minLoss_iff U).mp hu
    exact w.success h.2.1 (h.2.2 _ opt.1) opt
  · cases e : (finish I.w xs).value with
    | none => exact hz
    | some Z => exact (hz ⟨Z,s Z e⟩).elim

theorem tree (E : Type) [Fintype E] [DecidableEq E] (F : Type*) [Field F] [DecidableEq F]
    (t u : ℕ) : ∃ p : Tree E t u, ∀ (I : Input E F) x,
      let y := p.execute I x
      I.Sound y.value ∧ I.Success y.value ∧ y.cost ≤ threshold (Fintype.card E) := by
  choose c hc using (fun S T : Finset E => candidates F S T)
  obtain ⟨g,hg⟩ := twists E (Bit E t u)
  refine ⟨g.bind fun z => .done (c z.1 z.2),?_⟩
  intro I x
  have h := hg I.board x
  obtain ⟨o,hc⟩ := hc I.S I.T I rfl rfl
  obtain ⟨hs,hv,hf⟩ := o.opt
  simp only [Tree.execute,Gate.bind_run,Timed.bind,h.1,Gate.run,Timed.ret,Nat.add_zero]
  exact ⟨hs,hv,Nat.add_le_add h.2 (Nat.add_le_add hc hf)⟩

end
end Exhaustive
end Delta
