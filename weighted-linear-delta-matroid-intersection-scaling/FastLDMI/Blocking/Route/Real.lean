import FastLDMI.Blocking.Route.Split

/-! Chosen book vectors can be exchanged simultaneously for the
actual cofactor responses. On live rows this replacement affects
neither the support nor the Schur correction. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset Matrix Arms Arms.Dag Arms.TF Polar
open scoped symmDiff Matrix
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {h : V → V} {B C : Matrix V V K} {f g x y z : V → K}
  {s t u q D F U N : Finset V} {p r a b j l : V}
  {E E' : List (Arms.Slot V K)}
variable {I : Type} [Fintype I] [LinearOrder I]
  {A : I → I → K} {S L P Q R W : Finset I}
  {v : I → V → K} {d : I → Finset V} {tgt left right : I → K}
  {i k m n c e : I} {X Y : Band I V K} {G H J : List (Band I V K)}
variable {src : I → V}
variable {own : I → Band I V K} {Z : I → I → K}

open Arms.Restore



def spoke (B : Matrix V V K) (S : Finset I) (src : I → V) (own : I → Band I V K)
    (X : Band I V K) (u : I → K) : V → K :=
  ∑ j, (if j ∈ X.via then 0 else u j) • B (rowAt S src own j)

omit [DecidableEq V] in
theorem link_dot (u : I → K) :
    u ⬝ᵥ link B S src own X x = spoke B S src own X u ⬝ᵥ x := by
  rw [spoke,sum_dotProduct]
  unfold dotProduct
  apply sum_congr rfl
  intro j _
  simp only [link]
  by_cases e : j ∈ X.via
  · simp [e]
  simp only [if_neg e,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum,dotProduct]

theorem supp_dot {x y u : I → K} (s : Supp L u) (p : ∀ j ∈ L, x j = y j) :
    u ⬝ᵥ x = u ⬝ᵥ y := by
  apply sum_congr rfl
  intro j _
  by_cases e : j ∈ L
  · rw [p _ e]
  rw [s _ e,zero_mul,zero_mul]

def realA (B : Matrix V V K) (S P : Finset I) (src : I → V)
    (own : I → Band I V K) (d : I → Finset V) (A : I → I → K) (j : I) : I → K :=
  if j ∈ P \ S then link B S src own (own j) (echo B (d j) (own j).site.normal)
  else A j

namespace Picked
variable (w : Picked h B s p r G v d src own A S L left right P i k)
include w


theorem spoke_dot (g : X ∈ G) (z : n ∈ X.via) {u : I → K} (m : Supp L u) :
    u ⬝ᵥ A n = spoke B S src own X u ⬝ᵥ v n := by
  rw [←link_dot]
  exact supp_dot m (w.entry _ g _ z)

theorem prior {l : ℕ} {J : TF.Book V K l} {pos : Fin l → I} {u : I → K}
    {a : Fin l} (z : n ∈ P \ S) (m : Supp L u)
    (t : ∀ j, Higher A S L left right n j → u ⬝ᵥ A j = 0)
    (g : Place J v d (own n) pos) (e : pos a = n) :
    J.before (spoke B S src own (own n) u) a := by
  intro b p
  have b' := (g.exact _).mpr ⟨b,rfl⟩
  have h := w.area z
  rw [←g.vec,←w.spoke_dot h b' m]
  exact t _ ⟨w.members _ h b',e ▸ g.order p,w.same _ h _ (w.position z) _ b'⟩

theorem raise : Raised A (realA B S P src own d A) S L P left right := by
  refine ⟨fun i n => (if_neg n).symm,?_⟩
  intro j z u m t
  obtain ⟨_,F,pos,a,b⟩ := w.flag _ (w.area z)
  obtain ⟨q,e⟩ := (a.exact _).mp (w.position z)
  have h := b.leading (w.prior z m t a e)
  have x := (congrArg v e).symm.trans (a.vec q)
  have y := (congrArg d e).symm.trans (a.sel q)
  rw [w.spoke_dot (w.area z) (w.position z) m,x,realA,if_pos z,link_dot,y]
  exact not_iff_not.mp h.symm

end Picked
end
end FastLDMI.Blocking.Route
