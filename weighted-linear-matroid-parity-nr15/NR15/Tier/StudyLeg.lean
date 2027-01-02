import NR15.Tier.StudyMatch
import NR15.Tier.StudyRaw
import NR15.Tier.MarketReverse
import NR53.TerminalCompact
import NR53.PeelPeer

/-! Terminal numbering and its inverse are both obtained by a
single pass through the two addresses of each physical pair. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Matrix Finset Classical
open NR53.Branched NR53.Branched.Terminal
open NR15.Trace
variable {F : Type} [Field F] [DecidableEq F] {n r p h : ℕ}
  {τ : Reprice.Task (Ordinary.Name p (∅ : Selection r)) n} {v : Addr}

abbrev order (i : Chart.Axis p) := 2*i.1.val + leg i.2
def index (v : Addr) (l : ℕ) := Terminal.name v (l/2) (decide (l%2 ≠ 0))
def scatter {Y : Type} (y : Y) (p : ℕ) (v : Addr) (f : Mem Y) :=
  Market.plant y (2*p) (fun _ => true) (index v) f
def partner (p : ℕ) (v : Addr) :=
  scatter 0 p v (fun l => Terminal.name v (l/2) (decide (l%2 = 0)))

theorem quotient (i : Chart.Axis p) : order i / 2 = i.1.val := by
  unfold order leg;split <;> omega
theorem parity (i : Chart.Axis p) : decide (order i % 2 ≠ 0) = i.2 := by
  rcases i with ⟨i,b⟩
  cases b <;> simp [order,leg]

theorem name_eq (a : Branched.Names (layout τ) v) (i : Chart.Axis p) :
    index v (order i) = (allLegs τ i).val := by
  rw [index,quotient,parity]
  rcases i with ⟨i,b⟩
  cases b
  · exact a.tip i
  exact a.other i

theorem written {Y : Type} (a : Branched.Names (layout τ) v) (y : Y)
    (f : Mem Y) (i : Chart.Axis p) :
    scatter y p v f (allLegs τ i).val = f (order i) := by
  apply Market.plant_at
  · exact ⟨_,by unfold order leg;split <;> omega,rfl,name_eq a i⟩
  intro l e _ u
  obtain ⟨j,b,rfl⟩ := Market.unpack l e
  rw [show 2*j.val+leg b = order (j,b) from rfl,name_eq a] at u
  have g := (allLegs τ).injective (Fin.ext u)
  subst i
  rfl

theorem partner_eq (a : Branched.Names (layout τ) v) (i : Fin n) :
    partner p v i.val = ((layout τ).peer i).val := by
  obtain ⟨⟨j,b⟩,rfl⟩ := (allLegs τ).surjective i
  rw [partner,written a,quotient]
  change _ = ((layout τ).peer ((layout τ).leg (j,b))).val
  rw [Layout.peer_leg]
  have q : decide (order (j,b) % 2 = 0) = !b := by cases b <;> simp [order,leg]
  rw [q]
  cases b
  · exact a.other j
  exact a.tip j

theorem matched (τ : Reprice.Task (Ordinary.Name p (∅ : Selection r)) n) :
    Mates (Recording.label τ) (layout τ).peer := by
  have e (i : Fin n) : Recording.label τ ((layout τ).peer i) = Recording.label τ i ∧
      (layout τ).peer i ≠ i := by
    obtain ⟨⟨j,b⟩,rfl⟩ := (allLegs τ).surjective i
    change Recording.label τ ((layout τ).peer ((layout τ).leg (j,b))) = _ ∧ _
    rw [Layout.peer_leg]
    refine ⟨?_,?_⟩
    · change Recording.label τ (τ.place (.inl j,!b)) = Recording.label τ (τ.place (.inl j,b))
      simp [Recording.label,Reprice.Task.name]
    change (layout τ).peer ((layout τ).leg (j,b)) ≠ (layout τ).leg (j,b)
    rw [Layout.peer_leg]
    exact (layout τ).pair.ne (by cases b <;> simp)
  refine ⟨fun i => (e i).1,fun i => (e i).2,?_⟩
  intro i k r t
  exact Phys.Reader.binary τ k i _ r (e i).1 t (e i).2

theorem grouped (τ : Reprice.Task (Ordinary.Name p (∅ : Selection r)) n) :
    Closed (Recording.label τ) pairTag (allLegs τ) := by
  refine ⟨(allLegs τ).injective,?_,fun _ i _ => ((allLegs τ).surjective i).imp (fun _ g => g.symm)⟩
  rintro ⟨i,b⟩ ⟨j,c⟩ e
  change Recording.label τ (τ.place (.inl i,b)) = Recording.label τ (τ.place (.inl j,c)) at e
  have e := congrArg τ.name e
  simp [Recording.label,Reprice.Task.name,Reprice.Task.snd] at e
  subst j
  rfl

end NR15.Tier.Study
