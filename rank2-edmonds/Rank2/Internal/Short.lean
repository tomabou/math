import Rank2.Internal.Respond
import Rank2.Internal.LiftStar

/-! A general short-window finishing routine at an arbitrary regular
point. Also useful when the point was obtained by several shifts. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Short
open Pencil Transfer Surface Bundle

variable {m d h b w j k : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {a : Left m K} {C R : Mid m K} {e : Right m K} {z : Fin d → K}
    {u v : Fin m → K} {s : Support m} {τ : Fin k → Fin m}
    {D : Wire} {X : D K} {P : Code D (Point m)} {B : Code D (Point m)}
    {M : Code D (Face m)} {L : Code D (Layout m)} {σ : Fin k → SiteAddr D m}
    {Z : Code D (Point d)}

omit [DecidableEq K] in
theorem step (hr : Resolves C (scales u) R) (he : a*R*e = 0)
    (hv : Witness (moveL C R a) (advance C R) (moveR C R e) v) :
    Witness a C e (u+v) := by
  have ht := of_regular hv.1
  have hh := hr.compose ht
  unfold Witness
  rw [scales_add]
  refine ⟨hh.regular,?_⟩
  rw [transfer_move hr (of_regular hh.regular) ht,he,zero_add]
  exact hv.2

def plus (P B : Code D (Point m)) : Code D (Point m) :=
  .tab fun i => .add (P.atIdx i) (B.atIdx i)

theorem plus_ok (hp : Cost g P X u 0 h) (hb : Cost g B X v 0 j) :
    Cost g (plus P B) X (u+v) (m*7) (h+j+3) := by
  have ht := Cost.table (p := fun i => (P.atIdx i).add (B.atIdx i))
    (v := u+v) (fun i => (hp.get i).add (hb.get i))
  rw [Fintype.card_fin] at ht; exact ht

def insist (P : Code D (Point m)) (M : Code D (Face m)) (L : Code D (Layout m))
    (σ : Fin k → SiteAddr D m) (Z : Code D (Point d)) (hd : 6 ≤ d) :=
  Code.keep (Read.produce (Read.dense M) L σ Z hd)
    (plus (.seq .fst P) (.seq .snd .snd))

def insistW (m k : ℕ) := Read.produceW m k 42 + m*7

def insistH (h k : ℕ) := h + Read.produceH k h + 3

theorem insist_ok [Nonempty (Fin k)]
    (hr : Resolves C (scales u) R) (he : a*R*e = 0)
    (hp : Cost g P X u 0 h) (hm : Cost g M X (point a C R e) 0 h)
    (hl : Cost g L X vector 0 0) (hs : Addresses g σ X τ) (hz : Cost g Z X z 0 h)
    (hd : 6 ≤ d) (hi : Function.Injective z) (hc : Covers τ s)
    (hv : ¬Vanishes (moveL C R a) (advance C R) (moveR C R e) s 0) :
    Yields g (insist P M L σ Z hd) X (Witness a C e) (insistW m k) (insistH h k) := by
  obtain ⟨⟨f,v⟩,hh,hh'⟩ :=
    Read.produce_ok (Read.dense_ok hm) hl hs hz hd hi hc (t := 0) hv
  rcases hh' with ⟨_,hw⟩|⟨_,hw⟩
  · exact False.elim (hv (hw.mono (fun i => by simp [Support.all]) 0))
  have h₁ := Peek.fst (A := D) (B := Cut.Prediction m) g X (f,v)
  have h₂ := Peek.snd (A := D) (B := Cut.Prediction m) g X (f,v)
  have h₃ : Cost g (.seq (.fst : Code (Both D (Cut.Prediction m)) D) P) (X,f,v) u 0 h :=
    ⟨(Code.seq_meets h₁ hp.run).weaken le_rfl (by simp),hp.low⟩
  have ha := plus_ok h₃ (h₂.right.cost hh.low.2)
  exact ⟨_,(hh.keep ha).weaken le_rfl (by unfold insistH; omega),step hr he hw⟩

def obtainPoint (P : Code D (Point m)) (M : Code D (Face m)) (L : Code D (Layout m))
    (σ : Fin k → SiteAddr D m) (Z : Code D (Point d)) (hd : 6 ≤ d) :=
  Code.cond (.isZero (M.get none none)) (insist P M L σ Z hd) P

def cost (m k : ℕ) := 5+(1+insistW m k)

theorem obtain_ok [Nonempty (Fin k)]
    (hr : Resolves C (scales u) R)
    (hp : Cost g P X u 0 h) (hm : Cost g M X (point a C R e) 0 h)
    (hl : Cost g L X vector 0 0) (hs : Addresses g σ X τ) (hz : Cost g Z X z 0 h)
    (hd : 6 ≤ d) (hi : Function.Injective z) (hc : Covers τ s)
    (hv : a*R*e = 0 → ¬Vanishes (moveL C R a) (advance C R) (moveR C R e) s 0) :
    Yields g (obtainPoint P M L σ Z hd) X (Witness a C e) (cost m k) (insistH h k) := by
  have ht : Tests g (.isZero (M.get none none)) X (a*R*e = 0) 5 h :=
    Tests.make (hm.cell none none).test
      (decide_eq_true_iff.trans ⟨Cut.unit_eq_zero (z := a*R*e),fun hh => by
        change (a*R*e) () () = 0; rw [hh]; rfl⟩)
  refine (Yields.cond ht (fun he => insist_ok hr he hp hm hl hs hz hd hi hc (hv he))
    (r := P) ?_).weaken le_rfl (by unfold insistH; omega)
  intro hn
  exact ⟨_,hp.weaken (Nat.zero_le _) (by unfold insistH; omega),hr.regular,
    by rw [hr.res_eq]; exact hn⟩

end Rank2.Internal.Short
