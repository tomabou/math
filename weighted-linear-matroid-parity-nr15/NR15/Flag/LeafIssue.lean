import NR15.Flag.LeafBunch

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}
open Held.Online.Sweep
variable {d e : Held.Offset F} {α : Fin n → Fin n} {g₀ : Fin n → F}
  {v₁ : Held.Frame F} {r₀ : Tops F} {t₀ : ℕ}
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}
open Held.Online.Flex.Mass
open Stages Packing

open Branched.Rescan.Period

theorem beforePart_ok_layer (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Layered n z) (x : Positioned n z v₀) :
    let c := control z v b₁
    let Q := beforePart t c
    Valid Q v₀ (cutSize c) ∧
    Holds (n+1) (z.1.1.1.1.1.2+1) (labels c) (frames Q v₀ (cutSize c)) ∧
    values Q f (cutSize c) = f := by
  dsimp only [beforePart,cutSize]
  rw [(local_eq h v).1,(local_eq h v).2]
  exact (crossing_before_layer w h v a).correct (o:=true) x

theorem afterPart_ok_layer (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Layered n z)
    (x : Holds (n+1) (z.1.1.1.1.1.2+1) (labels (control z v b₁)) v₀) :
    let c := control z v b₁
    let Q := afterPart t c (owners (hopBack z))
    Valid Q v₀ (cutSize c) ∧ Positioned n (hopBack z) (frames Q v₀ (cutSize c)) ∧
    values Q f (cutSize c) = f := by
  dsimp only [afterPart,cutSize]
  rw [(local_eq h v).1,(local_eq h v).2]
  exact (crossing_after_layer w h v a).correct (o:=false) x

theorem request_ok_layer (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Layered n z) (x : Positioned n z v₀) :
    let c := control z v b₁
    Kept (n+1) (z.1.1.1.1.1.2+1) (labels c) (requestTape t c) v₀ (leading c) := by
  let c := control z v b₁
  have e := beforePart_ok_layer (f:=fun _ _ => 0) (t:=t) w h v a x
  have l := enter_correct w h v
  have m : Kept (n+1) (z.1.1.1.1.1.2+1) (labels c) (beforePart t c) v₀ (cutSize c) :=
    ⟨e.1,e.2.1⟩
  apply m.join
  unfold inwardSteps
  rw [(local_eq h v).1,stops_eq h]
  exact m.final.both (classes_stage w h v) (modes_correct h v)
    ((marks_stage w h v).uses l) (l.rows w.state.root.data.bound) l.cols

theorem resume_ok_layer (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Layered n z) (r : ∀ i : Fin n, r₀ i.val = topValues z i.val)
    (x : Holds (n+1) (z.1.1.1.1.1.2+1) (labels (control z v b₁)) v₀) :
    let c := control z v b₁
    let Q := resumeTape t (backInput z v b₁ r₀) (owners (hopBack z))
    Valid Q v₀ (trailing c) ∧ Positioned n (hopBack z) (frames Q v₀ (trailing c)) := by
  have l := leave_correct w h v r
  have m : Kept (n+1) (z.1.1.1.1.1.2+1) (labels (control z v b₁))
      (outwardSteps t (backInput z v b₁ r₀)) v₀ (stops (control z v b₁)) := by
    rw [outwardSteps,show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,(local_eq h v).1,stops_eq h]
    exact x.both (classes_stage w h v) (modes_correct h v)
      ((marks_stage w h v).uses l) (l.rows w.state.root.data.bound) l.cols
  have y := afterPart_ok_layer (f:=fun _ _ => 0) (t:=t) w h v a m.final
  refine ⟨m.valid.join y.1,?_⟩
  dsimp only [trailing,resumeTape]
  rw [show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,second_frames]
  exact y.2.1
theorem position_step_layer (w : Look R z P)
    (h : Denotes z n b₁) (v : Held.Frame F) (r : ∀ i : Fin n, r₀ i.val = topValues z i.val)
    (a : Layered n z) (x : Positioned n z v₀) :
    let Q := traceTape t z v b₁ r₀
    let k := spanOf (control z v b₁)
    Valid Q v₀ k ∧ Positioned n (hopBack z) (frames Q v₀ k) := by
  have j := request_ok_layer (t:=t) w h v a x
  have e := resume_ok_layer (t:=t) w h v a r j.final
  dsimp only [traceTape,eventTape,spanOf]
  rw [show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,second_frames]
  exact ⟨j.valid.join e.1,e.2⟩

theorem contact_step_layer (w : Look R z P)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Layered n z) :
    let c := control z v b₁
    let f' := values (requestTape t c) f (leading c)
    Depicts z.1.1.1.1.1.2 (rotate w.guide C) (w.guide.pullRow D.c) f' ∧ Alarm.Between (armed z) f' := by
  have y := crossing_before_layer w h v a
  have e : values (beforePart t (control z v b₁)) f (cutSize (control z v b₁)) = f := by
    rw [beforePart,cutSize,(local_eq h v).1,(local_eq h v).2]
    exact (section_ok y.refines y.fine y.coarse).values
  dsimp only [requestTape,leading]
  rw [second_values,e,inwardSteps,two_eq,(local_eq h v).1,stops_eq h]
  exact clock_table w q g (enter_correct w h v)

theorem finish_step_layer (w : Look R z P)
    (g : Depicts z.1.1.1.1.1.2 (rotate w.guide C) (w.guide.pullRow D.c) f)
    (h : Denotes z n b₁) (v : Held.Frame F) (r : ∀ i : Fin n, r₀ i.val = topValues z i.val)
    (a : Layered n z) :
    Depicts (hopBack z).1.1.1.1.1.2 (jump w C) w.peel.family.c
      (values (resumeTape t (backInput z v b₁ r₀) (owners (hopBack z))) f
        (trailing (control z v b₁))) := by
  have y := crossing_after_layer w h v a
  have e (B : Grid F) : values (afterPart t (control z v b₁) (owners (hopBack z))) B
      (cutSize (control z v b₁)) = B := by
    rw [afterPart,cutSize,(local_eq h v).1,(local_eq h v).2]
    exact (section_ok y.refines y.fine y.coarse).values
  rw [resumeTape,show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,trailing,second_values,e,
    outwardSteps,show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,two_eq,
    (local_eq h v).1,stops_eq h]
  exact new_table w g (leave_correct w h v r)

theorem stop_layer (w : Look R z P)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) (h : Denotes z n b₁) (v : Held.Frame F)
    (r : ∀ i : Fin n, r₀ i.val = topValues z i.val) (a : Layered n z) (x : Positioned n z v₀) :
    let Q := traceTape t z v b₁ r₀
    let c := control z v b₁
    Valid Q v₀ (spanOf c) ∧ Alarm.Between (armed z) (values Q f (leading c)) ∧
    Positioned n (hopBack z) (frames Q v₀ (spanOf c)) ∧
    (∃ N, Uncut A root (piles n (hopBack z)) (Wedge.home w.peel.hubs)
      w.peel.family.B (jump w C) N) ∧
    Depicts (hopBack z).1.1.1.1.1.2 (jump w C) w.peel.family.c (values Q f (spanOf c)) := by
  have d := position_step_layer (t:=t) w h v r a x
  have j := contact_step_layer (t:=t) w q g h v a
  refine ⟨d.1,?_,d.2,transition w q,?_⟩
  · dsimp only [traceTape,eventTape]
    rw [show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,first_values le_rfl]
    exact j.2
  dsimp only [traceTape,eventTape,spanOf]
  rw [show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,second_values]
  exact finish_step_layer w j.1 h v r a

namespace Issuer
variable (L : Issuer F)
theorem correct_layer (w : Look R z P)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) (h : Denotes z n b₁) (v : Held.Frame F)
    (r : ∀ i : Fin n, r₀ i.val = topValues z i.val) (a : Layered n z) (x : Positioned n z v₀) :
    let Q := L.commands t z v b₁ r₀
    let c := control z v b₁
    Valid Q v₀ (spanOf c) ∧ Alarm.Between (armed z) (values Q f (leading c)) ∧
    Positioned n (hopBack z) (frames Q v₀ (spanOf c)) ∧
    (∃ N, Uncut A root (piles n (hopBack z)) (Wedge.home w.peel.hubs)
      w.peel.family.B (jump w C) N) ∧
    Depicts (hopBack z).1.1.1.1.1.2 (jump w C) w.peel.family.c (values Q f (spanOf c)) ∧
    L.used t z v b₁ r₀ ≤ L.C * ((8 + bulks Q (spanOf c)) * (n+2)) := by
  obtain ⟨b,c,d,e,y⟩ := stop_layer (t:=t) w q g h v r a x
  have k := L.agrees t z v b₁ r₀
  dsimp only
  have u : leading (control z v b₁) ≤ spanOf (control z v b₁) := Nat.le_add_right _ _
  rw [k.values u,k.frames le_rfl,k.values le_rfl,k.bulks]
  refine ⟨k.valid b,c,d,e,y,?_⟩
  have l : localRows (control z v b₁) ≤ localCols (control z v b₁) := by
    rw [(local_eq h v).1,(local_eq h v).2]
    exact Nat.succ_le_succ w.state.root.data.bound
  have v' := L.payment t (backInput z v b₁ r₀) (owners (hopBack z)) l
  rw [show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,(local_eq h v).2] at v'
  exact v'

end Issuer
end Uncut
end NR53.Phys
