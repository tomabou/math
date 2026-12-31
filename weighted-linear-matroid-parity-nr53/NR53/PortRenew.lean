import NR53.PortFamily
import NR53.PortPair

/-! Gates never create unary frames. Their physical stacks are unchanged and their mates lose exactly the elapsed time, irrespective of other openings. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
section
open Finset Matrix Skew Skew.Hubs Stages Wedge
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H}
  {x x' : Cabinet F} {P : H → FamilyOut F (Fin n)} {i j : Fin n}
  {f : Fin n → Prop} {m : Fin n → Fin n} {Z : Finset (Fin n)}

namespace Portals
variable (b : Portals R x P f m) (w : Look R x P)
include b

theorem grouped (e : i ∈ protectedAxes f m) :
    Save.Fused w.guide (w.guide.toHead i) := by
  refine ⟨(w.guide.stage.common i).trans (b.hot w e),?_⟩
  intro j q
  have t : R.ofAxis j = R.ofAxis i := ((b.merge w).cells i e j).mp q
  obtain ⟨k,h,z⟩ := b.guarded e
  have d : j ∈ protectedAxes f m := ⟨k,h,b.alternatives h (z.trans t.symm)⟩
  refine ⟨?_,?_⟩
  · exact (show Wedge.home R j = Wedge.home R i by unfold Wedge.home;rw [t]).trans
      (b.pin w e).symm
  have r := b.vec w d
  rw [w.guide.coeff_pin] at r
  exact (smul_eq_zero.mp (sub_eq_self.mp r)).resolve_right (by
    intro a
    have u := congrFun a (w.guide.stage.pin j)
    simp [axis] at u)

include w

theorem pile_kept (e : i ∈ protectedAxes f m) (z : (piles n x i).1 = 0) :
    piles n (hopBack x) i = piles n x i := by
  rw [show piles n (hopBack x) i = w.peel.pile i from w.registered.pop i,Peel.pile,
    ite_eq_right (b.no_peel w i e),Look.stored,Save.record,ite_eq_left (b.grouped w e)]
  rw [longer,ite_eq_left z,← z];rfl

theorem cost_mate (h : f i) :
    evalAt n (hopBack x).1.1.1.2 (m i) = evalAt n x.1.1.1.2 (m i) - elapsed x := by
  change evalAt n (climb x).1.1.1.2 (m i) = _
  rw [w.priced,Look.price,Guide.advance,(b.kept w h).2.2.2.1]
  ring

end Portals

theorem Walk.fixed_gates (j : Walk R x P x') (b : Portals R x P f m) :
    (∀ i ∈ protectedAxes f m, (piles n x i).1 = 0 → piles n x' i = piles n x i) ∧
    (∀ i, f i → evalAt n x'.1.1.1.2 (m i) = evalAt n x.1.1.1.2 (m i) - leftTime x) ∧
    x'.1.1.2.1 = x.1.1.2.1 - leftTime x := by
  induction j with
  | stop _ e => simp [e]
  | @step U H u D R x v P w _ ih =>
    obtain ⟨h,s,p⟩ := ih (b.advance w)
    refine ⟨?_,?_,?_⟩
    · intro i a z
      have c := b.pile_kept w a z
      rw [h i a (by rw [c,z]),c]
    · intro i a
      rw [s i a,b.cost_mate w a,Look.spent,Int.ofNat_sub w.le]
      ring
    · rw [p,Look.spent,Int.ofNat_sub w.le]
      change x.1.1.2.1 - (elapsed x:ℤ) - _ = _
      ring

end

/-! Only temporary leaves have new prices. Every stored real part and the raw words on the ordinary side of the partition are literally preserved. -/
section
open Finset Matrix Module Skew Skew.Hubs Wedge
variable {F U H : Type} [Field F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {i j : Fin n}
  {f : Fin n → Prop} {m : Fin n → Fin n} {p s : Fin n → ℤ} {Z : Finset (Fin n)}
  {S T : Set H} {w u : ℤ} {x y : Ext F (Fin n → F)}
open Classical

def replaceTips (R : Hubs D H) (P : H → FamilyOut F (Fin n)) (f : Fin n → Prop)
    (p s : Fin n → ℤ) (k : H) : FamilyOut F (Fin n) :=
  if f (R.hub k) then leaves R p s k else P k

theorem renew_join {Q : H → FamilyOut F (Fin n)} (e : ∀ k ∈ S, P k = Q k)
    (w : ℤ) (x : Ext F (Fin n → F)) :
    Wedge.Raw (Join P S) w x ↔ Wedge.Raw (Join Q S) w x := by
  have h {P Q : H → FamilyOut F (Fin n)} {S : Set H} {w b : ℤ}
      {x y : Ext F (Fin n → F)} (a : Join P S w b x y) (e : ∀ k ∈ S, P k = Q k) :
      Join Q S w b x y := by
    induction a with
    | empty => exact .empty _
    | take r g _ ih =>
      exact .take r (by rw [← e _ r];exact g) (ih (fun k h => e _ h.1))
  exact ⟨fun ⟨_,_,g⟩ => ⟨_,_,h g e⟩,fun ⟨_,_,g⟩ => ⟨_,_,h g (fun k c => (e k c).symm)⟩⟩

theorem replace_payable (B : Form F (Fin n → F)) :
    payable (replaceTips R P f p s) (others R f) B Z w ↔ payable P (others R f) B Z w := by
  apply exists_congr
  intro x
  exact and_congr_left (fun _ => renew_join (fun _ g => ite_eq_right g) _ _)

theorem replace_load {q : Fin n → ℤ} {h : Fin n → Pile F}
    (l : Loaded R s p h P) (u : ∀ i, ¬f (Wedge.home R i) → p i = q i)
    (t : ∀ i, f (Wedge.home R i) → (h i).1 = 0) :
    Loaded R s q h (replaceTips R P f q s) := by
  intro k
  rw [replaceTips]
  split
  next y =>
    obtain ⟨j,b⟩ := R.exists_tip k
    refine .flat (R.own _) ⟨R.tip j,b,by rw [← b];exact R.diff _⟩ ?_ rfl
    intro i m
    exact t i (by rw [Wedge.home,show R.ofAxis i = k from m];exact y)
  next y =>
    refine (l k).move ?_ (fun i _ => .refl _)
    intro i m
    exact u i (by rw [Wedge.home,show R.ofAxis i = k from m];exact y)

theorem replace_aux {q : Fin n → ℤ} {h : Fin n → Pile F}
    (l : Loaded R s p h P) (u : ∀ i, ¬f (Wedge.home R i) → p i = q i)
    (t : ∀ i, f (Wedge.home R i) → (h i).1 = 0) (e : ∀ i, s i % 2 = 1)
    (c : AllGates D f) (y : ∀ i, f i → Wedge.home R i = i)
    (v : ∀ i, f i → SingleGate R (R.ofAxis i) (m i)) :
    Auxiliary R (replaceTips R P f q s) f m q s :=
  ⟨(replace_load l u t).shape e,e,c,y,v,fun i b => ite_eq_left
    (show f (Wedge.home R i) by rwa [y i b])⟩

end

end NR53.Front
