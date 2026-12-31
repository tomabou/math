import NR53.ReedProduce
import NR53.ReedPass
import NR53.WispCollect

/-! One execution returns an indexed order and the two lists of exact activity changes, with the amortized bound. -/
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

theorem sparse_deltas (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Packet F) (RecordOut F))
      (read : Code F ((Drawer F × Mem ℕ) × ℕ) (ℕ × ℕ)) (C M K L : ℕ), 0 < C ∧
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} {tips : Mem ℕ} {roots : Ids}
      (h : Opening c tips roots), roots.1 ≤ w.openingRoots.card →
      c.chart = litData (hopBack x).1.1 → logFactor n ≤ c.β →
      n ≤ 2^c.height → c.tree.1.2+4*n ≤ OrderTree.limit c.height →
      ∀ y : Look w.peel.hubs (hopBack x) w.peel.parts,
      let o := p.run (c.pack tips roots)
      let z := o.1.1
      let s := z.1.1
      ∃ v T t e j m l, Scanned h.beginAt s v T t e j m l ∧
        z.2 = (c.drawer s,c.bestList s) ∧ Funded c y v C M K z.1.2.1 s o.2 ∧
        o.1.2.1 = c.changesAt s roots ∧ Flips w.ranksIn y.ranksIn o.1.2.2 ∧
        y.Memorized (w.nextOrder y v) c.award (c.slim s) ∧
        y.PeakPins c.award (c.slim s) (c.selectedPins s) ∧
        ∀ i : Fin n, let a := read.run (z.2,i.val)
          a.1 = (c.slim s i.val,c.selectedPins s i.val) ∧ a.2 ≤ L*c.speed := by
  obtain ⟨p,r,C,K,L,pos,t⟩ := sparse_peaks F
  obtain ⟨b,D₁,D₂,v⟩ := changes_program F
  refine ⟨withChanges p b,r,C,D₁*2+D₂,K+(D₁*2+D₂),L,pos,?_⟩
  intro n U H _ D R x P w c tips roots h l a o z k y
  obtain ⟨d,T,t₁,t₂,j,m,f,q,e,A,u,v₀,r₀⟩ := t h l a o z k y
  obtain ⟨b₀,_,_,b₁,b₂,b₃⟩ := v (tips:=tips) (roots:=roots) a e
  obtain ⟨d₁,d₂⟩ := q.record y o h.list l A b₂ b₃
  rw [withChanges_run,b₀,b₁]
  exact ⟨d,T,t₁,t₂,j,m,f,q,e,d₁,rfl,d₂,u,v₀,r₀⟩

/-! Extending a funded calculation by a uniformly priced local routine. -/
section

theorem Funded.more {M : ℕ} (a : Funded c y d₀ C M K g s t)
    (q : roots.1 ≤ w.openingRoots.card) (b : τ ≤ k*c.surcharge roots) :
    Funded c y d₀ C (M+k) (K+k) g s (t+τ) := by
  obtain ⟨T,u,v,p⟩ := a
  refine ⟨T,u,v,?_⟩
  have z := Nat.mul_le_mul_left k (surcharge_plus (c:=c) y q)
  unfold RoomFor at *
  linarith only [p,z,b]

include y in
theorem Scanned.item_charge (p : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (roots : Ids)
    (a : τ ≤ K*(((c.changesAt s roots).1.1+1)*queryRate (c.surface s))) :
    τ ≤ K*c.surcharge roots :=
  a.trans (Nat.mul_le_mul_left K ((Nat.mul_le_mul_left _ p.query_limit).trans
    (p.front_charge y r roots)))

end

/-! The finite support list is exact, and reads of the output table agree everywhere. -/
section

def ShearsFor (w : Look R x P) (d : Shears F) :=
  (∀ i : Fin n, d.1 i.val = w.guide.coeff i) ∧ ListsAxes d.2 w.injected

include y in
theorem Scanned.shears_for (p : Scanned u s d₀ T t e j m l)
    (q : c.chart = litData (hopBack x).1.1)
    (r : logFactor n ≤ c.β) (a : Log.Listed roots w.openingRoots)
    (b : roots.1 ≤ w.openingRoots.card) :
    ShearsFor y (collectShears (shearAt (c.surface s)) (c.changesAt s roots).1) := by
  refine ⟨fun i => ?_,(gather_spec _ blank_exact _).1,?_⟩
  · simp only [collectShears,patch_read,p.shear_eq y q r]
    split
    · rfl
    next v => exact (by_contra fun z => v (p.caught y r a (Ne.symm z)))
  ext k
  rw [← Cue.occurs_iff,axes,mem_image]
  change hit (collectShears _ _).2 k ↔ _
  rw [collectShears_hit]
  constructor
  · rintro ⟨e,v⟩
    let i : Fin n := ⟨k,p.front_bound y r a b e⟩
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,fun z => v ((p.shear_eq y q r i).trans z)⟩,rfl⟩
  rintro ⟨i,v,rfl⟩
  have u := (mem_filter.mp v).2
  exact ⟨p.caught y r a u,by rwa [p.shear_eq y q r]⟩

end

end NR53.Front.Look.ScanEnv
