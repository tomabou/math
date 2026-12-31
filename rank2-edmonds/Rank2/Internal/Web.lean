import Rank2.Internal.Basic

/-! A common interface for scalar graph splits and width-three
bordered cuts. The coefficient monoid contains both directions.
The forward and backward transition data are written separately so
that no inversion is required except across a certified edge. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

structure Web (V A : Type) [Monoid A] where
  edge : V → V → Prop
  symm : ∀ {i j}, edge i j → edge j i
  irref : ∀ i, ¬edge i i
  link : V → V → A
  back : V → V → A
  left : ∀ {i z}, edge i z → back i z * link i z = 1
  right : ∀ {i z}, edge i z → link i z * back i z = 1
  flip : ∀ {i z u w}, edge i z →
    link u w = link u z * back i z * link i w →
    link w u = link w i * back z i * link z u
  rectangle : ∀ {i z u w}, edge i z →
    link u w = link u z * back i z * link i w →
    (edge u w ↔ edge u z ∧ edge i w)

namespace Web
variable {V A : Type} [Monoid A] {G : Web V A}
    {i z u v w x y : V} {P Q S T : Set V}

def Fits (G : Web V A) (i z u w : V) :=
  G.link u w = G.link u z * G.back i z * G.link i w

def Across (G : Web V A) (i z : V) (S T : Set V) :=
  ∀ u ∈ S, ∀ w ∈ T, G.Fits i z u w

def Between (G : Web V A) (S T : Set V) :=
  ∀ i ∈ S, ∀ z ∈ T, G.edge i z → G.Across i z S T

def Split (G : Web V A) (S : Set V) := G.Between S Sᶜ

theorem Fits.transpose (h : G.Fits i z u w) (he : G.edge i z) : G.Fits z i w u :=
  G.flip he h

theorem Fits.edges (h : G.Fits i z u w) (he : G.edge i z) :
    G.edge u w ↔ G.edge u z ∧ G.edge i w :=
  G.rectangle he h

theorem fits_row (he : G.edge i z) (w : V) : G.Fits i z i w := by
  rw [Fits,G.right he,one_mul]

theorem fits_col (he : G.edge i z) (u : V) : G.Fits i z u z := by
  rw [Fits,mul_assoc,G.left he,mul_one]


theorem Fits.prop (h : G.Fits x y u w) (h' : G.Fits x y u z)
    (hv : G.Fits i z x w) : G.Fits i z u w := by
  unfold Fits at *
  rw [h,h',hv]
  simp only [mul_assoc]

theorem Fits.extend (h : G.Fits i z u w) (h' : G.Fits i z x w)
    (hv : G.Fits x y u z) : G.Fits x y u w := by
  unfold Fits at *
  rw [h,h',hv]
  simp only [mul_assoc]

theorem Across.transpose (h : G.Across i z S T) (he : G.edge i z) : G.Across z i T S :=
  fun _ hw _ hu => (h _ hu _ hw).transpose he

theorem Across.pivot (h : G.Across i z S T) (h₀ : G.edge i z) (hx : x ∈ S) (hy : y ∈ T)
    (he : G.edge x y) : G.Across x y S T := by
  intro u hu w hw
  have hz : G.Fits x y u z := by
    have hr : G.link u y = G.link u z * G.back i z * G.link i y := h _ hu _ hy
    have ht : G.link x y = G.link x z * G.back i z * G.link i y := h _ hx _ hy
    have hh : G.link u z * G.back i z * G.link i y * G.back x y * G.link x z =
        G.link u z := by
      let a := G.link x z
      let b := G.back i z * G.link i y
      let d := G.back x y
      have habe : a * b = G.link x y := by rw [ht,mul_assoc]
      have ha : a * (b * d) = 1 := by rw [← mul_assoc,habe]; exact G.right he
      have hb : b * d * a = 1 := by
        have hxz := ((h _ hx _ hy).edges h₀).mp he |>.1
        calc
          _ = G.back x z * (a * (b*d)) * a := by
            rw [← mul_assoc (G.back x z) a,show a = G.link x z from rfl,G.left hxz,one_mul]
          _ = 1 := by rw [ha,mul_one]; exact G.left hxz
      rw [mul_assoc (G.link u z),mul_assoc (G.link u z),mul_assoc (G.link u z),
        hb,mul_one]
    exact (by rw [Fits,hr]; exact hh.symm)
  exact (h _ hu _ hw).extend (h _ hx _ hw) hz

theorem Across.between (h : G.Across i z S T) (h₀ : G.edge i z) : G.Between S T :=
  fun _ hx _ hy he => h.pivot h₀ hx hy he

theorem Across.mono (h : G.Across i z S T) (hs : P ⊆ S) (ht : Q ⊆ T) :
    G.Across i z P Q := fun _ hu _ hw => h _ (hs hu) _ (ht hw)

theorem Between.mono (h : G.Between S T) (hs : P ⊆ S) (ht : Q ⊆ T) : G.Between P Q :=
  fun _ hi _ hz he => (h _ (hs hi) _ (ht hz) he).mono hs ht

theorem Between.transpose (h : G.Between S T) : G.Between T S :=
  fun _ hi _ hz he => (h _ hz _ hi (G.symm he)).transpose (G.symm he)

theorem Split.compl (h : G.Split S) : G.Split Sᶜ := by
  rw [Split,compl_compl]
  exact Between.transpose h

theorem split_singleton (G : Web V A) (i : V) : G.Split {i} := by
  intro x hx z _ he u hu w _
  rw [Set.mem_singleton_iff] at hx hu
  subst x; subst u
  exact fits_row he w

theorem split_empty (G : Web V A) : G.Split ∅ := by
  intro i hi
  exact False.elim hi

theorem split_univ (G : Web V A) : G.Split Set.univ := by
  simpa using (G.split_empty).compl

theorem Fits.congr (h : G.Fits i z u w) {u' w' : V} (hu : u = u') (hw : w = w') :
    G.Fits i z u' w' := hu ▸ hw ▸ h

end Web

end Rank2.Internal.Cut

