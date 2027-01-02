import NR15.Frost.Package

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Frost

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a c : Deck F n} {b : ℕ} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

open Classical
variable {ρ ρ' : Fin n → ℕ} {g g' : Fin n → Fin n} {i' j' : Fin n}
  {Q : Matrix (Fin n) (Fin n) F} {D₀ : Plate F n}
  {u₀ u₁ : Fin n → Fin n → F}
  {w : Look A z P}
open NR53.Phys.Uncut
variable {a₀ a₁ : Pile F} {d₀ : Mem ℕ} {f' : Mem Bool} {m₀ m₁ : Mid F}
variable {T : ι → ℝ} {f₀ : ι → Mem Bool} {c₀ c₁ : Cache F} {t₀ : ℝ}
variable {u₀' u₁' : Dawn.Pack F} {p₀ p₁ : Pack F}
variable {a₁' a₂' : Bank.Input F} {y₀ y₁ : Dawn.Landing F}


theorem transfer (a : Bank.Input F) (h : Snapshot z a.1.2) (w : Bank.RunOne (put a z) y₀ t₀) :
    ∃ y₁, RunOne a y₁ t₀ ∧ Posted y₀.1 y₁.1 ∧ y₀.2 = y₁.2 := by
  obtain ⟨m,w,p,q,g,r⟩ := w
  let j := Bank.job (put a z)
  let v := Journal.levels (Repair.printed z).1.1 z
  obtain ⟨y,l,s,d,_,e,b⟩ := w
  have a₀ := started a h
  have k : Sees ((Dawn.ready j,j.2),v) (prepare a) :=
    ⟨a₀,rfl,by change v = Journal.levels (Repair.printed a.1.2).1.1 a.1.2
               unfold v; rw [h.dims,h.levels]⟩
  have d' : Run.Stopped Dawn.Step Dawn.more
      (((Dawn.ready j,j.2),v),leftTime (Dawn.ready j))
      ((y,j.2),Dawn.recorded l v) (↑(Dawn.toll j.2 l)+1) := d
  obtain ⟨s₁,u,t,r₀⟩ := complete d' k
  have g₀ : last y = fun _ => 0 := r₀.trans h.zero
  have z₁ : y₀.1 = unturn y (openingJob a).1.2.2.1 (openingJob a).1.2.2.2 := congrArg Prod.fst e
  have s₂ : Posted y₀.1 (stowed a s₁) := by rw [z₁]; exact post t.1 g₀
  have m₀ : m = s₁.1.2 := (congrArg Prod.snd e).trans t.2.2
  have j₀ : (Dawn.ready j).1 = (Dawn.ready (openingJob a)).1 := a₀.pair.front
  have b₀ : (Dawn.total j l:ℝ) ≤ t₀ := b
  refine ⟨_,⟨s₁,?_,rfl,?_,?_,?_,?_,r⟩,s₂,?_⟩
  · obtain ⟨i,k,o,w,m,l₁⟩ := u
    refine ⟨i,k,o,w,m,l₁.trans (le_trans ?_ b₀)⟩
    unfold Dawn.total;push_cast
    exact add_le_add_left (le_add_of_nonneg_left (by positivity)) _
  · change Tide.Safe (Dawn.ready (openingJob a)).1.1.1.1 j.2
    rw [← j₀]; exact s
  · change (Tide.price (Dawn.ready (openingJob a)) j.2:ℝ) ≤ _
    unfold Tide.price;rw [← j₀]
    exact (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))).trans b₀
  · rw [← h.dims];exact q
  · have q₁ : (Repair.printed y₀.1).1 = (Repair.printed s₁.1.1.1).1 := s₂.dims
    rw [← q₁];exact g
  · exact p.trans ((s₂.reduce m).trans (congrArg (Dawn.reduce (stowed a s₁)) m₀))


end NR15.Frost
