import Rank2.Family.Jobs

/-! Each of the three possible failures yields a payable request. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}
open Finset
open scoped Classical
variable {s : Shelf m k} {f f' : Jobs m}

namespace Jobs

def stop (j : Fin m) (S : Area m) : Jobs m := ⟨{j},∅,[⟨seed m,S⟩]⟩
def pair (i j : Fin m) (o : Policy m) (S : Area m) : Jobs m :=
  ⟨{i,j},∅,[⟨o.origin,S⟩]⟩
def ban (j : Fin m) (e : T) (o : Policy m) (S : Area m) : Jobs m :=
  ⟨{j},{e},[⟨o.origin,S⟩]⟩

theorem single_ok {F : Area m} {G : Finset (Line m)} {w : Wish m}
    (hF : F.Nonempty) (hF' : F.card ≤ 2) (hG : G ⊆ l.page.active)
    (hG' : G.card ≤ 1) (hw : Due k l.page w)
    (hp : ∀ l' : Log m K, Dropped l l' → l'.flat.Valid → Hears B D w l' →
      (∀ i ∈ F, Retains l l' i) → G ⊆ l'.page.active → False) :
    (Jobs.mk F G [w]).Valid k B D l := by
  refine ⟨fun w' he => (List.mem_singleton.mp he).symm ▸ hw,hG,hG',hF',
    card_pos.mpr hF,?_⟩
  intro l' hd hv hh
  by_contra! hz
  apply hp _ hd hv (hh w (List.mem_singleton_self _))
  · intro i hi
    by_contra hn
    have : 0 < (F ∩ losses l l').card := card_pos.mpr
      ⟨i,mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,hn⟩⟩⟩
    simp only [List.length_singleton] at hz
    omega
  · intro e he
    by_contra hn
    have : 0 < (G \ l'.page.active).card := card_pos.mpr ⟨e,mem_sdiff.mpr ⟨he,hn⟩⟩
    simp only [List.length_singleton] at hz
    omega

theorem stop_ok (hc : S.card ≤ k^2) (ha : ¬ Clip B D S (l.flat.axis (j,α))) :
    (stop j S).Valid k B D l := by
  apply single_ok (singleton_nonempty _) (by simp) (empty_subset _) (by simp)
    ⟨by change S.card ≤ 2*k^2;omega,Or.inl rfl⟩
  intro l' _ _ hh ht _
  apply ha
  exact (hh _ (ht j (mem_singleton_self _) α)).mono subset_union_right

theorem pair_ok (hl : Clean g h B D l) (he : l.recs e = some o)
    (hc : S.card ≤ packet k) (hx : Within S x) (hy : Within S y)
    (hdis : ∀ i', y i' ≠ 0 → ¬ Hits (l.flat.axis (i,α)) i')
    (hfree : EarlierFree B x y (l.flat.axis (i,α)) (l.flat.axis (j,β)) p q)
    (hbad : ¬ (o.ends.eqn (l.raw e)).Holds
      (mark B x y (l.flat.axis (i,α)) (l.flat.axis (j,β)) p q)) :
    (pair i j o S).Valid k B D l := by
  apply single_ok (insert_nonempty ..) (by simpa using card_insert_le i {j})
    (empty_subset _) (by simp) ⟨hc,Or.inr ⟨e,o,he,rfl⟩⟩
  intro l' _ _ hh ht _
  have hfail := (hl.cited.proper _ _ he).source.pair
    (Q:=o.origin.past ∪ S) subset_union_left
    (hx.mono subset_union_right) (hy.mono subset_union_right) hdis hfree hbad
  exact hfail.elim (fun h => h (hh _ (ht _ (mem_insert_self ..) α)))
    (fun h => h (hh _ (ht j (by simp) β)))

end Jobs
end Rank2.Local

