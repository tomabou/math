import FastLDMI.Prune.Shear

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Prune
open Arbor Polar Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {H : Finset V} {C : V → Prop} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {g : V → K}

theorem rewrite_row (u : Branch P C h q L l f b M)
    (r : ∀ i, C i → g i = f i) : Branch P C h q L l g b M := by
  refine ⟨u.low,u.positive,u.center,u.split,u.ordinary,u.parity,⟨(r h u.center).trans u.ready.1,
    fun i m => by rw [r _ m]; exact u.ready.2 _ m⟩,u.prices,?_,u.base,u.top⟩
  intro U _ _ e s k w
  rw [show g ∘ e = f ∘ e from funext fun i => r _ (s.mem i)]
  exact u.map s k w

variable (z : Forest P All x L)
include z

theorem coherent (H : Finset V) : (shear H x).Coherent := fun _ => z.fixed _ trivial

theorem fixedNode (u : x.m h = h) :
    Real P (fun i => x.m i = h) h x.q L (x.nodes h) := by
  have t := z.stored h trivial
  rw [u,show region All x.m h = (fun i => x.m i = h) by ext; simp [All,region]] at t
  exact t

theorem keep (w : x.m h = h) (r : ∀ j, x.m j = h → (shear H x).row j = 0)
    (s : record H x h = x.nodes h) :
    Real P (fun i => x.m i = h) h x.q ((shear H x).forward * L) (record H x h) := by
  rw [s]
  apply (fixedNode z w).congr rfl
  exact ⟨fun _ _ => rfl,fun i j u _ =>
    Decision.unchanged (coherent z H) (fun k e => r k (e.trans u)) _ _⟩

theorem fork (w : x.m h = h) (v : x.nodes h = .fork l f b a) (m : h ∈ H)
    (u : Branch P (fun i => x.m i = h) h x.q L l f b M) :
    Branch P (fun i => x.m i = h) h x.q ((shear H x).forward * L) l (row x) b M := by
  have e : (shear H x).row h = 1 := (column v m w).trans (if_pos rfl)
  have b' : Shift (fun i => x.m i = h) h x.q x.q 0 := by intro i _; split <;> omega
  have y := u.retouch ((coherent z H).retouch e L) e
    (fun i t n => by rw [← show x.m i = h from t]; exact order _ _ n) b' (by simpa using u.positive)
  rw [add_zero] at y
  exact rewrite_row y fun _ => join v m

theorem root (H : Finset V) (h : V) (w : x.m h = h) :
    Real P (fun i => x.m i = h) h x.q ((shear H x).forward * L) (record H x h) := by
  by_cases m : h ∈ H
  · cases v : x.nodes h with
    | point =>
      exact keep z w (by intro j p; simp [shear,entry,p,v]) (by simp [record,v,m])
    | pair R J =>
      exact keep z w (by intro j p; simp [shear,entry,p,v]) (by simp [record,v,m])
    | fork l f b a =>
      have t := fixedNode z w
      rw [v] at t
      rw [record,if_pos m,v]
      cases t with
      | fork u c => exact .fork (fork z w v m u) c
  exact keep z w (by intro j p; simp [shear,entry,p,m]) (if_neg m)


end
end FastLDMI.Prune
