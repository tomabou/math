import NR53.DawnExact
import NR53.VergeKeys

/-! For an unchanged group, two preserved activity bits determine all its velocities. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {r₀ : Fin n → F} {N : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}
open OrderTree.Log.Renew
variable {b₁ b₂ : ℕ} {g₁ : Mem ℕ} {i' : Fin n}
variable {src : Ids} {i₀ i₁ : Fin n}
open Skew.Hubs.Strand
variable {B₀ : ℕ} {b₂' : Fin n → Fin n}
variable {tips : Mem ℕ} {roots : Ids} {stops : ℕ}
open Reserve.Strand
variable {D₀ D₁ : Reserve.Index} {d : Reserve.Shelf} {A : Finset (Fin n)}
  {f : Fin n → Fin n} {b₃ : Mem ℕ} {tables : Reserve.Strand.Routes}
variable {index : Reserve.Strand.Register} {A₁ : Finset (Fin n)} {f₁ : Fin n → Fin n}
variable {a₃ : Filing} {f₂ : Mem ℕ}
variable {top baseKey : Mem ℕ} {lit : Reserve.Index} {raw : Mem (Pile F)}
  {a₄ : Filing} {k₄ : ℕ} {j₀ : Fin n}
open Phys.Uncut Phys.Reader.Collect
variable {a₅ : Filing} {ζ : Pocket F} {M' D' E' : ℕ} {h : Opening c tips roots}
variable {side₀ : Bool} {g₂ : ℕ} {W : Mem ℕ} {i₂ : Fin n} {l₀ : ℕ}
variable {u₄ : Bundle.Directory} {g₄ : Log.Book} {side₁ : Bool} {B₄ : Finset (Fin n)}
  {t₇ : Filing} {handle : Reserve.Shelf}

section

include y in
theorem fixed_velocity (i : Fin n)
    (a : ∀ j, w.guide.stage.pin j = w.guide.stage.pin i →
      y.guide.stage.pin j = w.guide.stage.pin j ∧ (w.guide.active j ↔ y.guide.active j)) :
    w.guide.velocity i = y.guide.velocity i := by
  have h := (a i rfl).1
  obtain ⟨j,b,d⟩ := has_tip w i
  have f : y.guide.stage.pin j = y.guide.stage.pin i := (a j b).1.trans (b.trans h.symm)
  have g : y.guide.stage.pin i ≠ j := by rwa [h]
  have e : w.guide.stage.level i = 1 ↔ y.guide.stage.level i = 1 := by
    rw [← leader_status,← leader_status,h]
    exact (a _ (w.guide.stage.fixed i)).2
  have e' : w.guide.stage.level i = 2 ↔ y.guide.stage.level i = 2 :=
    (other_status w i j b d).symm.trans ((a j b).2.trans (other_status y i j f g))
  have v : w.guide.stage.level i = y.guide.stage.level i := by
    have := w.guide.stage.max i
    have := y.guide.stage.max i
    omega
  rw [w.guide.speed,y.guide.speed,h,v]

def During (w : Look R x P) (f : Fin n → Fin n) (u : Bundle.Directory) :=
  ∀ s k, OnSide w f s k (Bundle.choose u s k)

theorem during_roster (p : During w w.childHub u₄) : w.Roster u₄ := p

end

/-! An unvisited key has exactly its old members and none of those axes is edited. -/
def untouchedKey (f : Fin n → Fin n) (A : Finset (Fin n)) (k : ℕ) :=
  ∀ i : Fin n, (f i).val = k → i ∉ A

theorem untouched (a : Filed f a₃) (q : Filed f₁ a₄)
    (z : ListsAxes d A) (e : ∀ i ∉ A, f i = f₁ i)
    (u : ¬hit (stamps a₃.1 a₄.1 d.1) k) :
    untouchedKey f A k ∧ ∀ i, (f i).val = k ↔ (f₁ i).val = k := by
  rw [stamps_seen] at u
  have s : untouchedKey f A k :=
    fun i h t => u (.inl (.inl ⟨_,(z.has _).mpr t,(a.key i).trans h⟩))
  have t : untouchedKey f₁ A k :=
    fun i h t => u (.inl (.inr ⟨_,(z.has _).mpr t,(q.key i).trans h⟩))
  exact ⟨s,fun i => ⟨fun r => (congrArg Fin.val (e i (s i r))).symm.trans r,
    fun r => (congrArg Fin.val (e i (t i r))).trans r⟩⟩

theorem OnSide.refine (h : OnSide w f side₀ k d)
    (g : ∀ i, (f i).val = k ↔ (f₁ i).val = k) : OnSide w f₁ side₀ k d :=
  ⟨h.1,fun j => (h.2 j).trans (exists_congr fun i =>
    and_congr Iff.rfl (and_congr (g i) Iff.rfl))⟩

end NR53.Front.Look.ScanEnv
