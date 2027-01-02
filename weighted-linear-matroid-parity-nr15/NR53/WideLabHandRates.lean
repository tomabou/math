import NR53.WideLabHandWitness
import NR53.WideLabHandPrimal

/-! Identify the simultaneous transfer by agreeing on every inverse column, without computing any global inverse. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids}
  {Y X : Type} {J : Type*} {T : J → ℝ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)
variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {a₂ : Spin.Structure (Fin m)} {S₀ S₁ : Finset V}
  {π₁ χ₂ p₂ s₂ : Fin m → ℤ}
variable {z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀}
open Branched.Rescan.Period Front Phys Phys.Bands.Level Packing Recovery
open NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Window F} {X₀ : J → Window F}
variable {d : Desk F} {w₀ : J → Desk F}
variable {stack : IndexStack F} {R : Region} {ν : V → R.H} {d₀ : V → ℕ}
  {x : Cabinet F} {C : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {D₀ H₀ : ℕ}
open Circuit
variable {o₁ : Bool} {board : Flip.Board F} {i₁ j₂ : ℕ}
open Elim
variable {M₀ : Form F (Fin (span n) → F)} {y₁ y₂ : Fin (span n)}
open Branched.Rescan.Period.Hidden
variable {δ : ℝ} {X₁ : Type} [Fintype X₁] {τ₁ : Reprice.Task X₁ n}
  {W₀ : Fin n → Fin n → F} {M₁ : (Fin n → F) →ₗ[F] (Fin n → F)}
  {E₁ : (Fin n → F) ≃ₗ[F] (Fin n → F)} {board₀ : Flip.Board F}

theorem same_columns {v : Fin n → F} (q : Phys.Within L v)
    {M N : (Fin n → F) →ₗ[F] (Fin m → F)}
    (e : ∀ i ∈ L, M (axis F i) = N (axis F i)) : M v = N v := by
  rw [← Phys.columns v,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : v i = 0
  · rw [h,zero_smul,map_zero,map_zero]
  rw [map_smul,map_smul,e i (q i h)]

theorem reaches (q : Verified x C root s) (t : r ≤ n)
    (b : Anchored B x r D₀ H₀ d₀) (w : Witness B x C root d₀ γ U)
    (a : Original B P τ₀ π₀ γ U) (u : CutList l₀)
    (v : Projection.Inverse x C root r D₀ H₀ W₀) (i : Fin n) :
    (firstStep U l₀).transfer (incl F (original n) (W₀ i)) =
      incl F (original n) (axis F i) := by
  by_cases c : ∃ g, i ∈ B.area g
  · obtain ⟨g,z⟩ := c
    obtain ⟨r,f,m⟩ := (w g).2
    have p := b.cuts g
    rw [b.region g] at z f
    refine Eq.trans (same_columns ((v i).inside p z)
      (M:=((firstStep U l₀).transfer.comp (incl F (original n))))
      (N:=((incl F (original n)).comp (colsMap r))) ?_) ?_
    · intro j h
      rw [← b.region g] at h
      rw [LinearMap.comp_apply,LinearMap.comp_apply,incl_axis,a.initial_axis u g h,
        colsMap_axis,sampled_first (a.confined g) m _ h]
    rw [LinearMap.comp_apply,(v i).back p z r f]
  rw [(v i).plain (mt (b.is_virtual q t i).mp c),incl_axis]
  refine (Quiet.idle_axis (origin_quiet a) (l:=l₀) ?_).1
  rintro g _ ⟨j,z,y⟩
  exact c ⟨g,(original n).injective y ▸ z⟩

theorem onto_cols (b : ∀ i, M₁ (W₀ i) = axis F i) : Function.Surjective (colsMap W₀) := by
  have h : M₁.comp (colsMap W₀) = LinearMap.id := by
    apply (Pi.basisFun F (Fin n)).ext
    intro i
    rw [Pi.basisFun_apply,LinearMap.comp_apply]
    exact (congrArg M₁ (colsMap_axis W₀ i)).trans (b i)
  have y : Function.LeftInverse M₁ (colsMap W₀) := fun x => DFunLike.congr_fun h x
  exact LinearMap.surjective_of_injective y.injective

theorem full_action (q : Verified x C root s) (t : r ≤ n)
    (b : Anchored B x r D₀ H₀ d₀) (w : Witness B x C root d₀ γ U)
    (a : Original B P τ₀ π₀ γ U) (u : CutList l₀)
    (v : Projection.Inverse x C root r D₀ H₀ W₀)
    (m : ∀ i, M₁ (W₀ i) = axis F i) :
    (firstStep U l₀).transfer = Circuit.extend (original n) M₁ := by
  let f := (firstStep U l₀).transfer
  let g := Circuit.extend (original n) M₁
  let y := (incl F (original n)).comp (colsMap W₀)
  have z : f.comp y = g.comp y := by
    apply (Pi.basisFun F (Fin n)).ext
    intro i
    rw [Pi.basisFun_apply]
    change f (incl F (original n) (colsMap W₀ (axis F i))) =
      g (incl F (original n) (colsMap W₀ (axis F i)))
    rw [colsMap_axis,show g = Circuit.extend (original n) M₁ from rfl,extend_on,m]
    exact reaches q t b w a u v i
  apply (Pi.basisFun F (Fin (span n))).ext
  intro j
  rw [Pi.basisFun_apply]
  change f (axis F j) = g (axis F j)
  by_cases e : j ∈ Set.range (original n)
  · obtain ⟨i,rfl⟩ := e
    obtain ⟨x,h⟩ := onto_cols m (axis F i)
    rw [← incl_axis,← h]
    exact DFunLike.congr_fun z x
  rw [show g = Circuit.extend (original n) M₁ from rfl,extend_out e]
  exact (Quiet.idle_axis (origin_quiet a) (l:=l₀)
    (fun _ _ ⟨i,_,h⟩ => e ⟨i,h⟩)).1

/-! Each old cut acts only on its own color classes, including after both compulsory moves. -/
namespace Closing
variable (h₀ : Closing d e B D k σ H)

include h₀

theorem same_input (b : Anchored B x r D₀ H₀ d₀)
    (g : V) (i : Fin n) (z : i ∈ B.area g) :
    inputColor d.screen B D (original n i) = rowBits n r i := by
  have y := h₀.input_color _ _ z
  rw [b.side,tones] at y
  unfold Branched.signs at y
  cases p : inputColor d.screen B D (original n i) <;>
    cases q : rowBits n r i <;> simp [p,q] at y ⊢

theorem entry_mask (b : Anchored B x r D₀ H₀ d₀)
    (w : Witness B x C root d₀ γ U) (a : Original B P τ₀ π₀ γ U)
    (z : Graded C (rowBits n r) Bool.not) (g : V) :
    Graded (physical (form (U g))) (inputColor d.screen B D ∘ original n) Bool.not := by
  intro i j t
  change (form (U g)).val (axis F i) (axis F j) ≠ 0 at t
  have m : i ∈ B.area g := by
    by_contra p
    exact t (by rw [(a.confined g).remote.no_contact p,LinearMap.zero_apply])
  have l : j ∈ B.area g := by
    by_contra p
    exact t (by rw [(form (U g)).skew,(a.confined g).remote.no_contact p,
      LinearMap.zero_apply,neg_zero])
  obtain ⟨v,_,u⟩ := (w g).2
  rw [sampled_second (a.confined g) u _ m _ l] at t
  simpa only [Function.comp_apply,h₀.same_input b g _ m,h₀.same_input b g _ l] using z i j t

theorem entry_side (b : Anchored B x r D₀ H₀ d₀) (q : Verified x C root B.side)
    (w : Witness B x C root d₀ γ U) (a : Original B P τ₀ π₀ γ U)
    (g : V) (i j : Fin n) (z : mat (U g) (axis F i) j ≠ 0) :
    inputColor d.screen B D (original n i) = inputColor d.screen B D (original n j) := by
  by_cases p : i = j
  · rw [p]
  have m : i ∈ B.area g := by
    by_contra l
    rw [old_axis (a.confined g) l] at z
    simp [axis,Ne.symm p] at z
  have l : j ∈ B.area g := by
    by_contra f
    rw [previous_row (a.confined g) j f] at z
    simp [axis,Ne.symm p] at z
  obtain ⟨v,y,u⟩ := (w g).2
  rw [sampled_first (a.confined g) u _ m] at z
  have c : i ∈ cell x (d₀ g) (B.axis g) := (b.region g) ▸ m
  rw [b.region] at y
  obtain ⟨P,_,f,_,e⟩ := q.branch c
  have r : B.side j = B.side i :=
    Projection.grade_tree f (fun i p => (e i p).1) y i c j z
  rw [h₀.input_color g _ m,h₀.input_color g _ l] at r
  unfold Branched.signs at r
  cases v : inputColor d.screen B D (original n i) <;>
    cases t : inputColor d.screen B D (original n j) <;> simp [v,t] at r ⊢

theorem first_preserves (b : Anchored B x r D₀ H₀ d₀) (q : Verified x C root B.side)
    (w : Witness B x C root d₀ γ U) (a : Original B P τ₀ π₀ γ U)
    (z : Graded C (rowBits n r) Bool.not) (u : l₀.Nodup) :
    Preserves (firstStep U l₀) (inputColor d.screen B D) := by
  refine .series (origin_quiet a) (apart B) u (fun g => ?_)
  exact .direct (f:=mat (U g)) (h₀.entry_side b q w a g) (h₀.entry_mask b w a z g)

end Closing

/-! The physical D.4 board is exactly the simultaneous contact form with both compulsory axes. -/
def extracts (n r : ℕ) (R : Reduce.Peel.State F) :=
  (Replace.factor false (images n r R),R.2.1)

def drafted (n r : ℕ) (R : Reduce.Peel.State F) (d : Desk F) : Hand.Call F :=
  ((n,(extracts n r R).1),(extracts n r R).2,frontBoard d)

def laid (n r : ℕ) (R : Reduce.Peel.State F) (b : Flip.Board F) (d : Desk F) : Flip.Board F :=
  decorate true ((d,b),Hand.output (Hand.setup (drafted n r R d)))

def transferOnly (f : (Fin n → F) →ₗ[F] (Fin n → F)) : Circuit.Part F (Fin n) :=
  ⟨f,emptyForm F (Fin n)⟩

theorem Closing.laid {R₁ : Reduce.Peel.State F}
    (h₀ : Closing d e B D k σ H) (t : CutList l₀)
    (q : Verified x C root B.side) (z : r ≤ n)
    (b : Anchored B x r D₀ H₀ d₀) (w : Witness B x C root d₀ γ U)
    (a : Original B P τ₀ π₀ γ U) (v : Projection.Inverse x C root r D₀ H₀ W₀)
    (y : Flip.Encodes board₀ C (rowBits n r)) (f : Forward n r R₁ W₀) :
    Flip.Encodes (Ledger.laid n r R₁ board₀ d)
      (physical (contactForm B.sockets B U D l₀ (Pad e H))) (inputColor d.screen B D) := by
  obtain ⟨E,M,μ,Q,pr,g,j₀,p,m⟩ := f.basis
  have u := h₀.front t
  have c := full_action q z b w a t v m
  have k₀ := h₀.first_preserves b q w a y.graded t.nodup
  let N := firstStep U l₀
  let G := transferOnly N.transfer
  let J := beforeEntry B D l₀ e H
  have o : G.contact.val = 0 := rfl
  have z₁ : Preserves G (inputColor d.screen B D) :=
    ⟨fun _ _ l => (l rfl).elim,k₀.rows⟩
  have out : Flip.Encodes (Hand.output (Hand.setup (drafted n r R₁ d)))
      (physical (G.add J)) (inputColor d.screen B D) := by
    refine Hand.result pr u (M:=M) (fun i => reverse_row j₀ g p i)
      (Form.table_alt _ _) (z₁.add u.graded) ?_
    intro i j
    rw [Circuit.Part.relabel o,show G.transfer = Circuit.extend (original n) M from c]
  rw [← before_eq]
  refine decorated out (k₀.add u.graded) ?_
  intro i j
  rw [Circuit.Part.entry,h₀.old_charges t a w y,Circuit.Part.relabel o]
  rfl

/-! Restore the full simultaneous board using the same stripped stack as the cut. -/
section
open Repair.Actual
variable {N η : ℕ} {n₀ r₂ η₀ N₀ : J → ℕ} {u₂ : J → Tables}
  {x₂ : J → Cabinet F} {b₂ : J → Flip.Board F} {d₂ : J → Desk F} {a₃ : Tables}

def raw (n : ℕ) (x : Cabinet F) (a : Tables) :=
  Observed.stack n (Hidden.keep a x)

def released (n r : ℕ) (x : Cabinet F) (a : Tables) (b : Flip.Board F) (d : Desk F) :=
  laid n r (raw n x a) b d

def headRate (δ : ℝ) (n η : ℕ) := headCost δ n (64*η^12)

structure Invoice (n r η N : ℕ) (x : Cabinet F) (a : Tables) (b : Flip.Board F)
    (d : Desk F) (δ : ℝ) : Prop where
  ticket : Hidden.Ticket n r η N x a b
  front : FeeBounds d δ (headRate δ n η)
  hand : Hand.Purse (drafted n r (raw n x a) d) δ (headRate δ n η)
  print : printCost (frontBoard d) ≤ headRate δ n η

theorem Closing.invoice (h₀ : Closing d e B D k σ H) (t : CutList l₀)
    (u : 0 < δ) (q : Hidden.Ticket n r η N x a₃ board₀)
    (step : k+1 ≤ 64*η^12)
    (rank : tally σ + 4*Fintype.card V + 1 ≤ 16*η^12) :
    Invoice n r η N x a₃ board₀ d δ := by
  have g := q.room
  have v := h₀.front t
  have h := (h₀.bounds t).2
  have p : 0 < η^12 := pow_pos q.positive _
  have a : tally (inputColor d.screen B D) + 1 ≤ 64 * η^12 := by omega
  refine ⟨q,h₀.fees t u step (by omega),?_,?_⟩
  · let y := images n r (raw n x a₃)
    have b := Replace.span_bound y.1
    have c : y.1 ≤ 4*r+2 := images_le g.setup g.rows
    have l := g.rank
    have z : 0 < Replace.spanSize y.1 := (Nat.zero_le _).trans_lt (Replace.span_lt _)
    exact Hand.allowance (u:=Replace.factor false y) u z v (by
      change Replace.spanSize y.1 + 2*tally (inputColor d.screen B D) + 1 ≤ _
      omega) _
  rw [print_cost v]
  exact stage_le u a

theorem Closing.output [NeZero n] (h₀ : Closing d e B D k σ H)
    (t : CutList l₀) (a : Original B P τ₀ π₀ γ U)
    (q : Verified x C (Recording.label τ₁) B.side) (z : r ≤ n)
    (b : Anchored B x r D₀ H₀ d₀) (w : Witness B x C (Recording.label τ₁) d₀ γ U)
    (m : Matched x (Recording.label τ₁) B.side)
    (y : Flip.Encodes board₀ C (rowBits n r))
    (f : Hidden.Ticket n r η N x (tables n r D₀ H₀ x) board₀) :
    Flip.Encodes (released n r x (tables n r D₀ H₀ x) board₀ d)
      (physical (contactForm B.sockets B U D l₀ (Pad e H))) (inputColor d.screen B D) := by
  obtain ⟨T,v⟩ := Projection.inverse_exists q z D₀ H₀
  exact h₀.laid t q z b w a v y (Hidden.forward q z f.length b.side m v f.room.setup)

/-! Express both wide multiplication costs in the common period budget. -/
theorem bound_head (u : 0 < δ) (t : δ ≤ 1/2)
    (q : Hidden.Ticket n r η N x a₃ board₀) :
    headRate δ n η ≤ 10000000 * entryFee δ η N 15 := by
  have p := q.positive
  have w := q.room.width
  have z := q.broad
  have a : span n + 64*η^12 ≤ 664 * N := by unfold span;omega
  have b : (64:ℝ)^(9/4+δ-1) ≤ 64^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num;linarith)
  have l : 1 ≤ (logFactor (200*N):ℝ)^2 := by
    exact one_le_pow₀ (by exact_mod_cast logFactor_pos (200*N))
  rw [← plain_rate _ p,headRate,headCost,wideTime,wideTime,
    Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)]
  calc
    _ ≤ (64^2 * ((η^12:ℕ):ℝ)^(9/4+δ-1)) * (664*(N:ℝ)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right b (by positivity))
        (by exact_mod_cast a) (by positivity) (by positivity)
    _ = 2719744 * ((((η^12:ℕ):ℝ)^(9/4+δ-1)) * N) := by ring
    _ ≤ _ := mul_le_mul (by norm_num) (le_mul_of_one_le_right (by positivity) l)
      (by positivity) (by norm_num)

theorem bound_hidden (u : 0 < δ) (t : δ ≤ 1/2) (p : 0 < η) :
    Hidden.reserve δ (η^12) N ≤ 10000000000000000 * entryFee δ η N 15 := by
  rw [← plain_rate _ p]
  exact (port_bound u t (pow_pos p _)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (WideChoice.use_plain ..) (sq_nonneg _)) (by norm_num))

end

end Ledger

end NR53.Wedge.Spin.Deferred
