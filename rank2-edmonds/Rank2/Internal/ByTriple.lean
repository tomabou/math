import Rank2.Internal.Corner

/-! Using the returned triple or continuing with the proof of absence.
The triple registers are address-only data. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open BoolMM

variable {m w h w' h' : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D B : Wire} {X : D K} {q : Code D (BoolMM.Result m)}
    {f : Code (Both D (BoolMM.Result m)) B} {p : Code D B} {R : B K → Prop} {T : Test m}

def byTriple (q : Code D (BoolMM.Result m)) (f : Code (Both D (BoolMM.Result m)) B) (p : Code D B) :=
  Code.keep q (.cond (.seq .snd .fst) f (.seq .fst p))

theorem byTriple_ok (hq : Yields g q X (Found T) w h)
    (hf : ∀ i t j, T i t j → Yields g f (X,true,i,t,j) R w' h')
    (hp : (∀ i t j, ¬ T i t j) → Yields g p X R w' h') :
    Yields g (byTriple q f p) X R (w+(1+w')) (max h h') := by
  obtain ⟨⟨u,i,t,j⟩,hc,ht⟩ := hq
  have hb := (Peek.snd (A := D) (B := BoolMM.Result m) g X (u,i,t,j)).left.cost (h := 0) trivial
  let F := Code.cond (.seq .snd .fst) f (.seq .fst p)
  have ha : Yields g F (X,u,i,t,j) R (1+w') h' := by
    cases u
    · obtain ⟨y,hy,he⟩ := hp (ht.2 rfl)
      have h₁ := Peek.fst (A := D) (B := BoolMM.Result m) g X (false,i,t,j)
      have h₂ : Cost g (.seq (.fst : Code (Both D (BoolMM.Result m)) D) p) (X,false,i,t,j) y w' h' :=
        ⟨(Code.seq_meets h₁ hy.run).weaken (by simp) (by simp),hy.low⟩
      exact ⟨_,(hb.cond (p := f) (q := .seq .fst p) h₂).weaken (by omega) (by omega),he⟩
    · obtain ⟨y,hy,he⟩ := hf _ _ _ (ht.1 rfl)
      exact ⟨_,(hb.cond (p := f) (q := .seq .fst p) hy).weaken (by omega) (by omega),he⟩
  exact Yields.keep hc ha

abbrev TripleSource (D : Wire) (m : ℕ) := Both D (BoolMM.Result m)

def a1 : SiteAddr (TripleSource D m) m := .seq (.seq .snd .snd) .fst
def a2 : SiteAddr (TripleSource D m) m := .seq (.seq (.seq .snd .snd) .snd) .fst
def a3 : SiteAddr (TripleSource D m) m := .seq (.seq (.seq .snd .snd) .snd) .snd

theorem at1 (g : Gauge K) (X : D K) (i t j : Fin m) : At g a1 (X,true,i,t,j) i :=
  ((Peek.snd (A := D) (B := BoolMM.Result m) g X (true,i,t,j)).right.left.cost (h := 0) trivial).weaken
    (by decide) le_rfl

theorem at2 (g : Gauge K) (X : D K) (i t j : Fin m) : At g a2 (X,true,i,t,j) t :=
  ((Peek.snd (A := D) (B := BoolMM.Result m) g X (true,i,t,j)).right.right.left.cost (h := 0) trivial).weaken
    (by decide) le_rfl

theorem at3 (g : Gauge K) (X : D K) (i t j : Fin m) : At g a3 (X,true,i,t,j) j :=
  ((Peek.snd (A := D) (B := BoolMM.Result m) g X (true,i,t,j)).right.right.right.cost (h := 0) trivial).weaken
    (by decide) le_rfl

end Rank2.Internal.Star
