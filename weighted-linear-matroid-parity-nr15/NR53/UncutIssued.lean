import NR53.UncutPhases
import NR53.FlexInvoice
import NR53.FlexAgree

/-! One full stop on one numerical table, including transfers, closing and opening. The intermediate table supplies the clock. Its continuation preserves the basis invariant and supplies the next scan. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical

section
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

def traceTape (t : ℕ) (z : Cabinet F) (v : Held.Frame F) (s : Pocket F) (r : Tops F) :=
  eventTape t (backInput z v s r) (owners (hopBack z))

def spanOf (a : Control F) := leading a + trailing a

theorem position_step (w : Look R z P)
    (h : Denotes z n b₁) (v : Held.Frame F) (r : ∀ i : Fin n, r₀ i.val = topValues z i.val)
    (a : Bands.Ordered n z) (x : Positioned n z v₀) :
    let Q := traceTape t z v b₁ r₀
    let k := spanOf (control z v b₁)
    Valid Q v₀ k ∧ Positioned n (hopBack z) (frames Q v₀ k) := by
  have j := request_ok (t:=t) w h v a x
  have e := resume_ok (t:=t) w h v a r j.final
  dsimp only [traceTape,eventTape,spanOf]
  rw [show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,second_frames]
  exact ⟨j.valid.join e.1,e.2⟩

theorem contact_step (w : Look R z P)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Bands.Ordered n z) :
    let c := control z v b₁
    let f' := values (requestTape t c) f (leading c)
    Depicts z.1.1.1.1.1.2 (rotate w.guide C) (w.guide.pullRow D.c) f' ∧ Alarm.Between (armed z) f' := by
  have y := crossing_before w h v a
  have e : values (beforePart t (control z v b₁)) f (cutSize (control z v b₁)) = f := by
    rw [beforePart,cutSize,(local_eq h v).1,(local_eq h v).2]
    exact (section_ok y.refines y.fine y.coarse).values
  dsimp only [requestTape,leading]
  rw [second_values,e,inwardSteps,two_eq,(local_eq h v).1,stops_eq h]
  exact clock_table w q g (enter_correct w h v)

theorem finish_step (w : Look R z P)
    (g : Depicts z.1.1.1.1.1.2 (rotate w.guide C) (w.guide.pullRow D.c) f)
    (h : Denotes z n b₁) (v : Held.Frame F) (r : ∀ i : Fin n, r₀ i.val = topValues z i.val)
    (a : Bands.Ordered n z) :
    Depicts (hopBack z).1.1.1.1.1.2 (jump w C) w.peel.family.c
      (values (resumeTape t (backInput z v b₁ r₀) (owners (hopBack z))) f
        (trailing (control z v b₁))) := by
  have y := crossing_after w h v a
  have e (B : Grid F) : values (afterPart t (control z v b₁) (owners (hopBack z))) B
      (cutSize (control z v b₁)) = B := by
    rw [afterPart,cutSize,(local_eq h v).1,(local_eq h v).2]
    exact (section_ok y.refines y.fine y.coarse).values
  rw [resumeTape,show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,trailing,second_values,e,
    outwardSteps,show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,two_eq,
    (local_eq h v).1,stops_eq h]
  exact new_table w g (leave_correct w h v r)

theorem stop (w : Look R z P)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) (h : Denotes z n b₁) (v : Held.Frame F)
    (r : ∀ i : Fin n, r₀ i.val = topValues z i.val) (a : Bands.Ordered n z) (x : Positioned n z v₀) :
    let Q := traceTape t z v b₁ r₀
    let c := control z v b₁
    Valid Q v₀ (spanOf c) ∧ Alarm.Between (armed z) (values Q f (leading c)) ∧
    Positioned n (hopBack z) (frames Q v₀ (spanOf c)) ∧
    (∃ N, Uncut A root (piles n (hopBack z)) (Wedge.home w.peel.hubs)
      w.peel.family.B (jump w C) N) ∧
    Depicts (hopBack z).1.1.1.1.1.2 (jump w C) w.peel.family.c (values Q f (spanOf c)) := by
  have d := position_step (t:=t) w h v r a x
  have j := contact_step (t:=t) w q g h v a
  refine ⟨d.1,?_,d.2,transition w q,?_⟩
  · dsimp only [traceTape,eventTape]
    rw [show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,first_values le_rfl]
    exact j.2
  dsimp only [traceTape,eventTape,spanOf]
  rw [show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,second_values]
  exact finish_step w j.1 h v r a

/-! Generation cost is bounded by the number of scalar commands plus one linear pass per actual bulk transfer. The estimate refers to the generated commands themselves. -/
def bill (a : Control F) (p : Mem ℕ) (o : Bool) :=
  stops a + 1 + invoice (localCols a) (localRows a) p (labels a) o

def requestBill (a : Control F) := bill a (ownerList a.1) true
def resumeBill (a : Control F) (y : Mem ℕ) := bill a y false

theorem bill_floor (a : Control F) (p : Mem ℕ) (o : Bool) :
    stops a + 1 + (localCols a+1+(localCols a+1)) ≤ bill a p o :=
  Nat.add_le_add le_rfl (invoice_pos ..)

theorem bill_split (a : Control F) (p : Mem ℕ) (o : Bool) :
    1 ≤ (bill a p o:ℝ) ∧ (localCols a:ℝ) ≤ bill a p o ∧ charge a ≤ bill a p o ∧
    (invoice (localCols a) (localRows a) p (labels a) o:ℝ) ≤ bill a p o ∧
    (leading a:ℝ) ≤ bill a p o ∧ (trailing a:ℝ) ≤ bill a p o := by
  have q := bill_floor a p o
  have b : charge a ≤ bill a p o := by rw [charge,← Nat.cast_add_one];exact Nat.cast_le.mpr (Nat.le_add_right _ _)
  refine ⟨(charge_units a).1.trans b,(charge_units a).2.2.trans b,b,
    Nat.cast_le.mpr (Nat.le_add_left _ _),Nat.cast_le.mpr ?_,Nat.cast_le.mpr ?_⟩ <;>
      simp only [leading,trailing,cutSize] <;> omega

theorem bill_bound (a : Control F) (p : Mem ℕ) (o : Bool) (h : localRows a ≤ localCols a) :
    bill a p o ≤ (4 + bulks (sectionTape F t o (localCols a) (localRows a) p (labels a))
      (cutSize a)) * (localCols a+1) := by
  let k := bulks (sectionTape F t o (localCols a) (localRows a) p (labels a)) (cutSize a)
  have v : invoice (localCols a) (localRows a) p (labels a) o ≤
      2*(localCols a+1) + k * localCols a := cost_section h
  change localRows a + localCols a + 1 + _ ≤ (4+k)*(localCols a+1)
  rw [add_mul 4,mul_add k]
  omega

theorem is_plain {B : Held.Offset F} {a : Mem Bool} {m : ℕ} :
    bulks (two t m B a) n = 0 := by
  apply idle_hits
  intro i _
  have v := (two_type (t:=t) (m:=m) (d:=B) (g:=a) (i:=i)).2
  exact (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) v))

theorem request_bound (a : Control F) (h : localRows a ≤ localCols a) :
    requestBill a ≤ (4 + bulks (requestTape t a) (leading a)) * (localCols a+1) := by
  have e : bulks (requestTape t a) (leading a) =
      bulks (beforePart t a) (cutSize a) + bulks (inwardSteps t a) (stops a) := hits_join _
  rw [e,inwardSteps,is_plain,Nat.add_zero]
  exact bill_bound a _ _ h

theorem resume_bound (a : Back F) (y : Mem ℕ) (h : localRows a.1 ≤ localCols a.1) :
    resumeBill a.1 y ≤ (4 + bulks (resumeTape t a y) (trailing a.1)) * (localCols a.1+1) := by
  have e : bulks (resumeTape t a y) (trailing a.1) =
      bulks (outwardSteps t a) (stops a.1) + bulks (afterPart t a.1 y) (cutSize a.1) := hits_join _
  rw [e,outwardSteps,is_plain,Nat.zero_add]
  exact bill_bound a.1 _ _ h

/-! Both phases generate dense instruction tapes using finite code. The clock request does not depend on any later information. -/
abbrev ToClock (F : Type) := ℕ × Control F
abbrev FromClock (F : Type) := (ℕ × Back F) × Mem ℕ

theorem fixed_cut : Fixed F (cutSize (F:=F)) := fixed_cols.inc fixed_cols
theorem paid_request :
    Paid F (fun x : ToClock F => x) (fun x => densify (leading x.2) (requestTape x.1 x.2))
      (fun x => (requestBill x.2:ℝ)) := by
  let T := fun x : ToClock F => (requestBill x.2:ℝ)
  have k (x : ToClock F) := bill_split x.2 (ownerList x.2.1) true
  have h : Budget T := fun x => (k x).1
  have u (x : ToClock F) : (localCols x.2:ℝ) ≤ T x := (k x).2.1
  have r := Fixed.var (F:=F) (X:=ToClock F)
  have c := r.snd.seq fixed_cols
  have l := (r.snd.paid (fun x => x) h).seq (paid_labels _ h u)
  have a := paid_names r.snd.fst.fst.snd.fst.fst r.snd.fst.fst.snd.snd.snd (fun x => x) h u
  have g := Fixed.var (F:=F) (X:=ToClock F × Mem ℕ × Mem ℕ)
  have f : Paid F (fun x : ToClock F => x) (fun x => densify (cutSize x.2) (beforePart x.1 x.2)) T := by
    apply (Paid.input.pair (a.pair l)).seq
    exact paid_section g.fst.fst (.bit true) (g.fst.seq c) (g.fst.snd.seq fixed_rows)
      g.snd.fst g.snd.snd _ h (fun x => (k x).2.2.2.1)
  exact Held.Online.Flex.combine ((r.snd.seq fixed_cut).paid _ h) ((fixed_stops r.snd).paid _ h)
    f (fee_inward.mono (fun x => (k x).2.2.1)) h (fun x => (k x).2.2.2.2.1)

theorem paid_resume :
    Paid F (fun x : FromClock F => x)
      (fun x => densify (trailing x.1.2.1) (resumeTape x.1.1 x.1.2 x.2))
      (fun x => (resumeBill x.1.2.1 x.2:ℝ)) := by
  let T := fun x : FromClock F => (resumeBill x.1.2.1 x.2:ℝ)
  have k (x : FromClock F) := bill_split x.1.2.1 x.2 false
  have h : Budget T := fun x => (k x).1
  have u (x : FromClock F) : (localCols x.1.2.1:ℝ) ≤ T x := (k x).2.1
  have r := Fixed.var (F:=F) (X:=FromClock F)
  have a := r.fst.snd.fst
  have l := (a.paid (fun x => x) h).seq (paid_labels _ h u)
  have g := Fixed.var (F:=F) (X:=FromClock F × Mem ℕ)
  have f : Paid F (fun x : FromClock F => x)
      (fun x => densify (cutSize x.1.2.1) (afterPart x.1.1 x.1.2.1 x.2)) T := by
    apply (Paid.input.pair l).seq
    exact paid_section g.fst.fst.fst (.bit false) (g.fst.seq (a.seq fixed_cols))
      (g.fst.seq (a.seq fixed_rows)) g.fst.snd g.snd _ h (fun x => (k x).2.2.2.1)
  have b := (r.fst.paid (fun x => x) h).seq ((fee_outward.pull (fun x : FromClock F => x.1)).mono
    (fun x => (k x).2.2.1))
  exact Held.Online.Flex.combine ((fixed_stops a).paid _ h) ((a.seq fixed_cut).paid _ h)
    b f h (fun x => (k x).2.2.2.2.2)

end Uncut
end

/-! Two fixed finite programs with a shared constant. The first code emits only the part up to the clock. Its input type contains no subsequent frame, duration or list of ties. -/
section
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {G : Set (Fin n)}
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

section

structure Issuer (F : Type) [Field F] [DecidableEq F] where
  request : Code F (ToClock F) (Tape F)
  resume : Code F (FromClock F) (Tape F)
  C : ℕ
  left : ∀ (t : ℕ) (a : Control F),
    (request.run (t,a)).1 = densify (leading a) (requestTape t a) ∧
    (request.run (t,a)).2 ≤ C * requestBill a
  right : ∀ (t : ℕ) (a : Back F) (y : Mem ℕ),
    (resume.run ((t,a),y)).1 = densify (trailing a.1) (resumeTape t a y) ∧
    (resume.run ((t,a),y)).2 ≤ C * resumeBill a.1 y

theorem issuer (F : Type) [Field F] [DecidableEq F] : Nonempty (Issuer F) := by
  obtain ⟨p,C,h⟩ := paid_request (F:=F)
  obtain ⟨q,D,k⟩ := paid_resume (F:=F)
  refine ⟨p,q,C+D,?_,?_⟩
  · intro t a
    have r := h (t,a)
    have g : (p.run (t,a)).2 ≤ C*requestBill a := by apply (Nat.cast_le (α:=ℝ)).mp;rw [Nat.cast_mul];exact r.2
    exact ⟨r.1,g.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩
  intro t a y
  have r := k ((t,a),y)
  have g : (q.run ((t,a),y)).2 ≤ D*resumeBill a.1 y := by apply (Nat.cast_le (α:=ℝ)).mp;rw [Nat.cast_mul];exact r.2
  exact ⟨r.1,g.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))⟩

namespace Issuer
variable (L : Issuer F)

def issued (t : ℕ) (a : Back F) (y : Mem ℕ) : Tape F :=
  stitch (L.request.run (t,a.1)).1 (leading a.1) (L.resume.run ((t,a),y)).1

def price (t : ℕ) (a : Back F) (y : Mem ℕ) :=
  (L.request.run (t,a.1)).2 + (L.resume.run ((t,a),y)).2

theorem equal (t : ℕ) (a : Back F) (y : Mem ℕ) :
    densify (spanOf a.1) (L.issued t a y) = densify (spanOf a.1) (eventTape t a y) := by
  rw [issued,(L.left t a.1).1,(L.right t a y).1]
  exact dense_stitch

theorem payment (t : ℕ) (a : Back F) (y : Mem ℕ) (h : localRows a.1 ≤ localCols a.1) :
    L.price t a y ≤ L.C * ((8 + bulks (eventTape t a y) (spanOf a.1)) * (localCols a.1+1)) := by
  refine (Nat.add_le_add (L.left t a.1).2 (L.right t a y).2).trans ?_
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  refine (Nat.add_le_add (request_bound (t:=t) a.1 h) (resume_bound (t:=t) a y h)).trans_eq ?_
  have u : bulks (eventTape t a y) (spanOf a.1) =
      bulks (requestTape t a.1) (leading a.1) + bulks (resumeTape t a y) (trailing a.1) := hits_join _
  rw [u];ring

end Issuer

end

/-! One stop with actual issued commands. All cost terms are from the two program evaluations and the number of transfers in their own output. -/
namespace Issuer
variable (L : Issuer F)

def commands (t : ℕ) (z : Cabinet F) (v : Held.Frame F) (s : Pocket F) (r : Tops F) :=
  L.issued t (backInput z v s r) (owners (hopBack z))

def used (t : ℕ) (z : Cabinet F) (v : Held.Frame F) (s : Pocket F) (r : Tops F) :=
  L.price t (backInput z v s r) (owners (hopBack z))

theorem agrees (t : ℕ) (z : Cabinet F) (v : Held.Frame F) (s : Pocket F) (r : Tops F) :
    Agrees (L.commands t z v s r) (traceTape t z v s r) (spanOf (control z v s)) :=
  L.equal t (backInput z v s r) (owners (hopBack z))

theorem correct (w : Look R z P)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) (h : Denotes z n b₁) (v : Held.Frame F)
    (r : ∀ i : Fin n, r₀ i.val = topValues z i.val) (a : Bands.Ordered n z) (x : Positioned n z v₀) :
    let Q := L.commands t z v b₁ r₀
    let c := control z v b₁
    Valid Q v₀ (spanOf c) ∧ Alarm.Between (armed z) (values Q f (leading c)) ∧
    Positioned n (hopBack z) (frames Q v₀ (spanOf c)) ∧
    (∃ N, Uncut A root (piles n (hopBack z)) (Wedge.home w.peel.hubs)
      w.peel.family.B (jump w C) N) ∧
    Depicts (hopBack z).1.1.1.1.1.2 (jump w C) w.peel.family.c (values Q f (spanOf c)) ∧
    L.used t z v b₁ r₀ ≤ L.C * ((8 + bulks Q (spanOf c)) * (n+2)) := by
  obtain ⟨b,c,d,e,y⟩ := stop (t:=t) w q g h v r a x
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
end

end NR53.Phys
