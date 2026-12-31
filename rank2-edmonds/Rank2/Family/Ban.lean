import Rank2.Family.Fail

/-! Once a crossing is used, drop just this equation for the
remaining queries of the pass. -/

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

theorem Jobs.ban_ok (hl : Clean g h B D l) (he : l.recs e = some o)
    (hS : Pocket l.flat.toRoute j S) (hc : S.card ≤ k^2)
    (hs : e ∈ l.page.active) (ho : e ∉ l.page.own j)
    (hx : Within S x) (hr : regular B (scales x))
    (hbad : ¬ (o.ends.eqn (l.raw e)).Holds (trail B x (l.flat.axis (j,α)))) :
    (Jobs.ban j e o S).Valid k B D l := by
  apply Jobs.single_ok (singleton_nonempty _) (by simp) (singleton_subset_iff.mpr hs) (by simp)
    ⟨by change S.card ≤ 2*k^2;omega,Or.inr ⟨e,o,he,rfl⟩⟩
  intro l' hd hv hh ht hh'
  have hj : Retains l l' j := ht j (mem_singleton_self _)
  have hn := (Page.at_active (u:=l.page) he).mp hs
  have hn' := (Page.at_active (u:=l'.page) (hd.prior e _ he).1).mp (hh' (mem_singleton_self _))
  have hi : o.ends.l.1 ∉ S := fun hi' =>
    ho ((Page.at_own (u:=l.page) he).mpr ((hS.mem hn).mp hi'))
  obtain ⟨v,hv',h₁,h₂⟩ := hj.witness hl hv hd hS hi hn'
  have ht' := (hl.ends he (hd.less _ hv')).mp h₁
  exact (hl.cited.proper _ _ he).source.cross (Q:=o.origin.past ∪ S) subset_union_left
    (hx.mono subset_union_right) hr hbad (hh _ (hj α))
    ⟨v,hh _ hv',h₁,fun _ h => h₂ _ (hx _ h)⟩
    (fun _ => ⟨v,hh _ hv',ht',fun _ h => h₂ _ (hx _ h)⟩)

end Rank2.Local

