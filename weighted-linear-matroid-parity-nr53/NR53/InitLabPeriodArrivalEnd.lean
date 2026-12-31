import NR53.InitLabPeriodArrivalRead
import NR53.LapwingWatchIssue
import NR53.LapwingCrossInitial
import NR53.LapwingFareGates
import NR53.TieLabStockIssue
import NR53.InitLabPeriodStrideWatch

/-! The two-gate tariff and the zero-grade identity equate the arrival test to attainability with exactly two fewer singletons. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Spin.Deferred Spin.Deferred.Ledger UpperFile
open Ordinary Recovery.Extract Substitute.Pool Rack NR53.Interval
open scoped Classical

section
variable {F G U : Type} [Field F] [DecidableEq F] {n m d h k rank H N w : ℕ} {δ : ℝ}
  {root : Fin n → Fin n} {V₀ : Type} [Fintype V₀] [DecidableEq V₀]
  {A : Mat F d m} {cost : Fin m → ℤ} {J : Selection m} {L : Prices d h}
  {g : Fin n → Prop} {q : Fin n → Fin n}
  {ρ : Fin n → ℕ} {prior : Cabinet F}
  {n₀ κ : ℕ}
  [Fintype U] [Fintype G] {D : Family F (Fin n) U} {R : Hubs D G}
open Phys.Reader Restitch Restart
variable {l : Answer} {opt : ℕ × ℕ × Bool} {b : Addr} {s : Slim.Start F} {c : Stock F}
  {z : Depot F} {board : Tableau F} {span tick t : ℕ} {f : Mem ℕ}
  {τ : Reprice.Task (Ordinary.Name m (chosen d l.2)) n}
  {e : ↥(chosen d l.2) → Fin n} {pieces : G → FamilyOut F (Fin n)}
  {L' : Prices d h} {J₁ : Selection m} {ι : Fin n ↪ Fin n₀}
  {i : Fin n} {y : Cabinet F}
namespace Bound
variable {S T : Selection d} {u : ↥S → Fin n} {j : Fin n}

set_option maxHeartbeats 575000 in
theorem arrival_achievable (p : Portals R y pieces g q)
    (a : Auxiliary R pieces g q (evalAt n y.1.1.1.2) (Front.paint n y.1.1))
    (t : y.1.1.2.1 = 0)
    (inj : Function.Injective u)
    (cover : ∀ i, (∃ j, u j = i) ↔ ∃ j, g j ∧ q j = i) :
    arrival y = true ↔
      ∃ T ⊆ S, (S \ T).card = 2 ∧ Achievable (startHubs R y.1.1) (others R g) u T := by
  have h : Skew.Hubs.Shape (startHubs R y.1.1) (evalAt n y.1.1.1.2)
      (Front.paint n y.1.1) pieces :=
    ⟨(p.stack.saved.shape paint_odd).real,(p.stack.saved.shape paint_odd).place⟩
  have eq (T : Selection d) :
      Achievable (startHubs R y.1.1) (others R g) u T ↔
      payable pieces (others R g) (matrixForm D.form) (removed u T)
        (-(∑ i ∈ removed u T, evalAt n y.1.1.1.2 i)) :=
    (zero_grade h p.stack.root.priced).symm
  rw [arrival_ports p t]
  constructor
  · rintro ⟨i,k,b₀⟩
    obtain ⟨j,l,v,b₁⟩ := (a.tariff k).mp b₀
    obtain ⟨i₀,r⟩ := (cover (q i)).mpr ⟨i,k,rfl⟩
    obtain ⟨j₀,s⟩ := (cover (q j)).mpr ⟨j,l,rfl⟩
    have ne : u i₀ ≠ u j₀ := by rw [r,s]; exact a.separate_mates k l v
    obtain ⟨T,b,c,m⟩ := removal_exists u ne
    refine ⟨T,b,c,?_⟩
    rw [eq,m,r,s]
    exact (priced_pair p a t i j k l v).mp b₁
  rintro ⟨T,_,n₀,x⟩
  obtain ⟨i₀,j₀,ne,m⟩ := removal_read u inj n₀
  obtain ⟨i,k,r⟩ := (cover (u i₀)).mp ⟨i₀,rfl⟩
  obtain ⟨j,l,s⟩ := (cover (u j₀)).mp ⟨j₀,rfl⟩
  have v : i ≠ j := fun h => ne (r.symm.trans ((congrArg q h).trans s))
  rw [eq,m,← r,← s] at x
  exact ⟨i,k,(a.tariff k).mpr ⟨j,l,v,(priced_pair p a t i j k l v).mpr x⟩⟩

end Bound
end

/-! A gate scan decides exhaustion even with a virtual lower forest. The solver is used only for its mathematical reflection lemma. -/
section
variable {F G U : Type} [Field F] [DecidableEq F] {n m d h k rank H N w : ℕ} {δ : ℝ}
  {root : Fin n → Fin n} {V₀ : Type} [Fintype V₀] [DecidableEq V₀]
  {A : Mat F d m} {cost : Fin m → ℤ} {J : Selection m} {L : Prices d h}
  {g : Fin n → Prop} {q : Fin n → Fin n}
  {ρ : Fin n → ℕ} {prior : Cabinet F}
  {n₀ κ : ℕ} {o : Ledger.Atlas F V₀ n₀ d m}
  [Fintype U] [Fintype G] {D : Family F (Fin n) U} {R : Hubs D G}
open Phys.Reader Restitch Restart

section
variable {l : Answer} {opt : ℕ × ℕ × Bool} {b : Addr} {s : Slim.Start F} {c : Stock F}
  {z : Depot F} {board : Tableau F} {span tick t : ℕ} (f : Mem ℕ)
  {τ : Reprice.Task (Ordinary.Name m (chosen d l.2)) n}
  {e : ↥(chosen d l.2) → Fin n} {pieces : G → FamilyOut F (Fin n)}
  {L' : Prices d h} {J₁ : Selection m} {ι : Fin n ↪ Fin n₀}
  {i : Fin n} {y : Cabinet F}
namespace Bound
variable (v : Live (a₁:=l) τ (Branched.start z 0) c b root board opt rank H N t span tick ρ prior R g q e)
  (info : Guided (a₁:=l) τ (Branched.start z 0) c root R g q e)
  (gates : AllGates D g)

include v info gates in
set_option maxHeartbeats 850000 in
theorem arrival_exhausted {book : Ledger.Log F}
    (u : Watched o A cost L J book κ l τ c (Branched.start z 0) root board R)
    (kp : 0 < k) (de : 0 < δ) (sub : SubtreeEstimate δ)
    (machine : Stock.Engine F k δ) :
    arrival (Branched.start z 0) = false ↔ Exhausted A cost L J (chosen d l.2) := by
  obtain ⟨i,b₀⟩ := v.stage.request.pos
  let inst : NeZero n := ⟨(lt_of_le_of_lt (Nat.zero_le _) (e ⟨i,b₀⟩).isLt).ne'⟩
  obtain ⟨Q,sv⟩ := v.stage.serve kp de sub machine
  have eqv := (u.issue v info sv).1
  obtain ⟨parts,p⟩ := info.initial v gates
  have p₀ : Portals R (Branched.start z 0) parts g q := p
  have a := p₀.aux_of_flat (fun j h => old_flat v.stage j ⟨j,h,Or.inl rfl⟩)
  rw [← Bool.not_eq_true,arrival_achievable p₀ a rfl v.stage.request.gates
    v.stage.request.cover,u.feasible.exhausted_iff]
  constructor
  · intro blocked K T tie aug
    exact blocked ⟨T,tie.sub,aug.2.2,(eqv T tie.sub).mpr ⟨K,tie⟩⟩
  rintro no ⟨T,t₁,t₂,hit⟩
  obtain ⟨K,tie⟩ := (eqv T t₁).mp hit
  exact no K T tie ⟨tie.basis,t₁,t₂⟩

end Bound
end

/-! The gate test on the current kit characterizes mathematical exhaustion, including after any number of completed elementary moves. -/
section
variable {l : Answer} {opt : ℕ × ℕ × Bool} {b : Addr} {s : Slim.Start F} {c : Stock F}
  {z : Depot F} {board : Tableau F} {span tick t : ℕ} {f : Mem ℕ}
  {τ : Reprice.Task (Ordinary.Name m (chosen d l.2)) n}
  {e : ↥(chosen d l.2) → Fin n} {pieces : G → FamilyOut F (Fin n)}
  {L' : Prices d h} {J₁ : Selection m} {ι : Fin n ↪ Fin n₀}
  {i : Fin n} {y : Cabinet F}
namespace Bound
namespace Turn
variable {a : Turn F}
  {τ : Reprice.Task (Ordinary.Name m (chosen d a.params.2.2.1.2)) n}
  {e : ↥(chosen d a.params.2.2.1.2) → Fin n}

theorem AttachedTo.exhausted
    (u : a.AttachedTo o A cost L J κ τ root rank H N ρ prior g q e z tick)
    (kp : 0 < k) (de : 0 < δ) (sub : SubtreeEstimate δ)
    (machine : Stock.Engine F k δ) :
    arrival (Branched.start z 0) = false ↔ Exhausted A cost L J (chosen d a.params.2.2.1.2) := by
  obtain ⟨U,G,fu,fg,D,R,w,v,info,gates⟩ := u
  exact arrival_exhausted v info gates w kp de sub machine

end Turn
end Bound
end

end

end NR53.Branched.Rescan.Period
