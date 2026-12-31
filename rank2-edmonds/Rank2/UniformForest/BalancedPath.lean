import Rank2.UniformForest.BalancedSlice

/-! The shape and all register projections are independent of the
control labels a family returns. -/
set_option autoImplicit false
namespace Rank2.UniformForest.Balanced
open Forest Forest.Vault Online

variable {I R : Type} {L G : I → Type} {V : I → Wire}
    {A : Wire} {l : List I} {view : R → I} {γ : ∀ i, G i → L i}
    {f : ∀ i, Flow A (fun _ : L i => V i)}
    {c b n h : ℕ}

open scoped Classical

theorem bound₁ (e : l.length ≤ 2^(h+1)) :
    (earlier l).length ≤ 2^h := by
  rw [pow_succ] at e
  rw [earlier,List.length_take,cut]
  omega

theorem bound₂ (e : l.length ≤ 2^(h+1)) :
    (later l).length ≤ 2^h := by
  rw [pow_succ] at e
  rw [later,List.length_drop,cut]
  omega

noncomputable def path (A : Wire) (V : I → Wire) :
    ∀ (h : ℕ) (l : List I), l.length ≤ 2^h → ∀ i, i ∈ l →
      Code (skeleton A V h l) (V i)
  | 0,[],_,_,hi => (List.not_mem_nil hi).elim
  | 0,j::l,e,i,hi => by
    have hx : l=[] := List.length_eq_zero_iff.mp (by change l.length+1 ≤ 1 at e;omega)
    have hj : i=j := by simpa [hx] using hi
    subst i
    exact .fst
  | h+1,l,e,i,hi =>
    if he : i ∈ earlier l then
      .seq .fst (path A V h _ (bound₁ e) i he)
    else
      .seq .snd (path A V h _ (bound₂ e) i (rest hi he))

theorem path_one (A : Wire) (V : I → Wire) (i : I) (e : [i].length ≤ 2^0)
    (hi : i ∈ [i]) :
    path A V 0 [i] e i hi = .fst := by
  rw [path]

structure Box (view : R → I) (γ : ∀ i, G i → L i) (l : List I) where
  labels : Guard (∀ i, i ∈ l → L i)
  get : ∀ r, view r ∈ l → G (view r)
  valid : ∀ r (hr : view r ∈ l), γ _ (get r hr) = labels.spec (view r) hr

namespace Box

noncomputable def embed (A : Wire) (V : I → Wire)
    (h : ℕ) (e : l.length ≤ 2^h) (v : Box view γ l) :
    Vault L V l where
  wire := skeleton A V h l
  get i hi := (v.labels.spec i hi, path A V h l e i hi)

noncomputable def value (A : Wire) (V : I → Wire) (v : Box view γ l) :
    Vault L V l :=
  embed A V (levels l.length) (levels_bound _) v

theorem correct (v : Box view γ l) (A : Wire) (V : I → Wire)
    (r : R) (h : view r ∈ l) :
    γ _ (v.get r h) = ((v.value A V).get _ h).1 :=
  v.valid r h

@[macro_inline] def blank (view : R → I) (γ : ∀ i, G i → L i) : Box view γ [] where
  labels := Guard.wrap fun _ h => (List.not_mem_nil h).elim
  get _ h := (List.not_mem_nil h).elim
  valid _ h := (List.not_mem_nil h).elim

theorem blank_eq (view : R → I) (γ : ∀ i, G i → L i) (A : Wire) (V : I → Wire) :
    (blank view γ).embed A V 0 (by simp) = Vault.blank L V A := by
  unfold embed Vault.blank
  congr 1
  funext i hi
  exact (List.not_mem_nil hi).elim

theorem extract {i j : I} (h : i ∈ [j]) : j = i := by
  simpa [eq_comm] using h

@[macro_inline] def unit (view : R → I) (γ : ∀ i, G i → L i) (i : I) (a : G i) :
    Box view γ [i] where
  labels := Guard.wrap fun _ h => Eq.mp (congrArg L (extract h)) (γ i a)
  get _ h := Eq.mp (congrArg G (extract h)) a
  valid r hr := by
    rw [Guard.spec_wrap]
    have z : ∀ j (hj : i=j),
        γ j (Eq.mp (congrArg G hj) a) = Eq.mp (congrArg L hj) (γ i a) := by
      rintro _ rfl
      rfl
    exact z _ (extract hr)

theorem unit_eq (view : R → I) (γ : ∀ i, G i → L i)
    (A : Wire) (V : I → Wire) (i : I) (a : G i) :
    (unit view γ i a).embed A V 0 (by simp) =
      (Vault.blank L V A).push (γ i a) := by
  unfold embed Vault.push
  congr 1
  funext j hj
  obtain rfl := extract hj
  simp [unit,Guard.spec_wrap,path_one]
  rfl

end Box
end Rank2.UniformForest.Balanced
