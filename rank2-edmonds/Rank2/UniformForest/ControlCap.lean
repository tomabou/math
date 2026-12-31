import Rank2.UniformForest.KeepSurvey
import Rank2.Forest.Construction

/-! The finite-control side of the charged quota scan. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


open PairScan

variable {T : Forest.Tree B} {L : Lead m (Fin p)} {G : Guide m (Fin p)}
    {f g : Bank A Unit (Line m)} {a : Sample A m (Option (Fin p))}

variable {I J : Type} {iOrder : I → ℕ} {jOrder : J → ℕ}

variable {s : Sight A Y} {l : Layout Y} {o : Ref Y}
    {e : I → Line m} {d : ℕ}

variable {z₁ : Bank A (Line m) I} {a₁ : Bank A (Line m) Unit}
    {P : Shelf A m}

variable {O : Memory m p} {U : Finset Y.nodes}
    {H : Tracks O Y} {book : Archive O} {W₀ : Archive.Advice book H}
    {R : Y.nodes → Shelf A m}

namespace Ports

variable {z₂ : Bank A (Line m) (Line m)}


variable {x : A K} {r₀ : I} {W₁ : Wire} {y : W₁ K}

def Returns (h : K → ℕ) (F : Flow A (fun _ : I => W₁)) (x : A K)
    (i : I) (y : W₁ K) := ∃ s, Trace h F x s 0 (.send i y)

namespace Returns

variable {F : Flow A (fun _ : I => W₁)}

theorem branch {G : Flow A (fun _ : I => W₁)} {R : Code A Flag}
    {e : Bool} (hr : Reads h R x e)
    (hf : Returns h (if e then F else G) x r₀ y) :
    Returns h (.branch R F G) x r₀ y := by
  rw [← hr.1] at hf
  obtain ⟨_,hs⟩ := hf
  exact ⟨_,by simpa only [hr.2,Nat.max_zero] using Trace.branch R hs⟩

theorem after {T : Wire} {R : Code T A} {d : T K}
    (hr : Reads h R d x) (hf : Returns h F x r₀ y) :
    Returns h (.after R F) d r₀ y := by
  rw [← hr.1] at hf
  obtain ⟨_,hs⟩ := hf
  exact ⟨_,by simpa only [hr.2,Nat.max_zero] using Trace.after R hs⟩

theorem send {R : Code A W₁} (hr : Reads h R x y) :
    Returns h (.send r₀ R) x r₀ y :=
  ⟨(R.run h x).work,by rw [← hr.1,← hr.2];exact Trace.send (V:=fun _ => W₁) h x r₀ R⟩

theorem bind {G : I → Select W₁ J} {i : J}
    (hf : Returns h F x r₀ y) (hg : Neutral h (G r₀) y i) :
    Returns h (F.bind G) x i y := by
  obtain ⟨_,hs⟩ := hf
  obtain ⟨_,ht⟩ := hg
  exact ⟨_,hs.bind ht⟩

theorem walk (h : K → ℕ) (x : A K) (e : I → Bool) (l : List I) (k : ℕ) :
    Returns h (CapList.walk e l) (x,k)
      ((l.filter e).take k,decide (k ≤ (l.filter e).length)) x := by
  induction l generalizing k with
  | nil =>
    rw [CapList.walk]
    refine branch (e:=decide (k ≤ 0)) ⟨rfl,rfl⟩ ?_
    simp only [List.filter_nil,List.take_nil,List.length_nil]
    cases k <;> simp <;> exact send ⟨rfl,rfl⟩
  | cons i l ih =>
    rw [CapList.walk]
    refine branch (e:=decide (k ≤ 0)) ⟨rfl,rfl⟩ ?_
    cases k with
    | zero =>
      rw [ite_eq_left (show decide (0 ≤ 0) = true by decide)]
      simp only [List.take_zero,Nat.zero_le,decide_true]
      exact send ⟨rfl,rfl⟩

    | succ k =>
      rw [ite_eq_right (by simp : ¬ decide (k+1 ≤ 0) = true)]
      refine branch (e:=e i) ⟨rfl,rfl⟩ ?_
      by_cases hi : e i = true
      · rw [ite_eq_left hi]
        refine after (x:=(x,k)) ⟨rfl,rfl⟩ ?_
        refine bind (ih k) ?_
        simp [hi]
        exact .label ..
      rw [ite_eq_right hi]
      simpa [hi] using ih (k+1)

end Returns
end Ports
end Queue
end Rank2.UniformForest
