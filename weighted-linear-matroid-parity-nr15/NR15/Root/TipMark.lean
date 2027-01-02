import NR15.Root.TipSignal

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

variable {B : Pack F} {z₀ y₀ : Sheet F} {θ ψ : ℕ → F} {J₁ J₂ : Net.Plan}
  {k₀ : I} {v₀ : Index.Receipt}

variable (a₀ : Event X D x J y L i j z₀ M)
include a₀

theorem tip_grows : Grows X y z₀ := (a₀.advance.test.growth (a₀.prior.ext.live.trans a₀.prior.start.2)).1
theorem tip_reads (l : ℕ) : Listens y z₀ (trigger y z₀ l) := (tip_grows a₀).listens _

theorem tip_old (w : k ∈ x.named ∪ D) (l : ℕ) :
    trigger y z₀ l k = delta F l k :=
  compute_old ((a₀.issued.old w).trans_le a₀.prior.ext.later) _

theorem tip_first : trigger y z₀ j j = 1 := by
  rw [tip_old a₀ a₀.candidate,delta,store_same]
theorem tip_second :
    trigger y z₀ (y.link i) (y.link i) = 1 ∧ trigger y z₀ (y.link i) j = 0 := by
  rw [tip_old a₀ a₀.candidate,tip_old a₀ (mem_union_left _ a₀.receiver)]
  simp [delta,store,a₀.low.ne']

theorem tip_signal : Signal x D j (trigger y z₀ j) := by
  constructor
  · intro k m u
    rw [tip_old a₀ m]; exact store_other _ _ u
  intro h
  exact (tip_grows a₀).compute_mute a₀.prior.done
    (a₀.issued.away h a₀.finish.script.grow) fun _ u => store_other _ _ u

theorem local_mark :
    ∃ P t Q, M = P ++ t :: Q ∧
      (∀ θ : ℕ → F, Listens y z₀ θ → Signal x D j θ →
        Stops θ P ∧ route θ t.1 = θ j ∧ Stops θ Q) ∧
      (Clear y z₀ j (y.link i) → Correction y z₀ j (y.link i) t.1 Q) := by
  rcases a₀.arm.arm with h|h
  · obtain ⟨P,t,Q,e,w,u⟩ := (a₀.awake h).1
    exact ⟨P,t,Q,e,fun θ l p => w θ l (a₀.signal h p).2.1,u⟩
  obtain ⟨d,_⟩ := a₀.prior.absent a₀.arm.prev h
  have m : j ∈ D := a₀.issued.live ▸ h.2
  obtain ⟨_,P,w⟩ := a₀.advance.test.gone d.2 a₀.hub_not m
    (a₀.issued.away m a₀.prior.script.grow)
  refine ⟨[],(direct F j,shell P),[],w,?_,?_⟩
  · simp [Stops,route,direct]
  exact fun _ => ⟨0,fun _ _ => by simp [route,direct],by simp⟩

end NR15.Root.Loom
