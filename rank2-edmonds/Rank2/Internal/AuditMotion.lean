import Rank2.Internal.AuditSheet

/-! Six single-site updates backed by the direct lane addresses. We
use the numerical device's clock and height bounds without increasing
the number of avoidance calls or the polynomial batch size. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Lanes
open Internal Expose Expose.Play Expose.Device
open scoped Classical

variable {m i j d k w h : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {z : Fin d → K} {u : Fin m → K} {D : Book m k K}
    {G : Roads m} {S : Schedule m} {a : Data m} {M : Surface m K}
    {σ : Fin 6 → Fin m} {J : Finset (Fin 6)} {l : Fin 6} {t : K}
    {b : Right m K} {C : Mid m K} {c : Left m K}

def update (a : Data m) (f : Gear d m k) (σ : Fin 6 → Fin m) (J : Finset (Fin 6))
    (l : Fin 6) (i : ℕ) : Gear.RunWindow d m k :=
  (select f a σ J l).keep (recordF d (f.cursor i) (σ l))

def applyAt (a : Data m) (f : Gear d m k) (σ : Fin 6 → Fin m) (J : Finset (Fin 6))
    (l : Fin 6) (i : ℕ) : Gear.RunWindow d m k :=
  if k ∣ i+1 then (update a f σ J l i).seq (resetF d f.mult) else update a f σ J l i

theorem Covers.applyAt (ha : Covers a G S) (f : Gear d m k)
    (e : Device.State g h j z c C b i u D)
    (hm : Advance G S σ M D.flat (insert l J)) (hl : l ∉ J) (hi : i < 12*m) :
    ∃ u' D', Cost g (Lanes.applyAt a f σ J l i) (entry z u D) (entry z u' D')
      (stepW m k f.w + f.fresh i) (f.heat j) ∧ Device.State g h j z c C b (i+1) u' D' ∧
      Advance G S σ M D'.flat J := by
  obtain ⟨s,hp,hr,hs⟩ := ha.select f e.data σ J l
  have h₁ : height g s ≤ Book.factorH j := by
    obtain ⟨p,rfl⟩ := hr
    exact e.data.symbols.2 p
  have hv := e.free (f.cursor i) le_rfl
  have he := e.change hi hv hr (Transfer.of_regular hs.regular) (hm.tiny.zero (Transfer.of_regular hs.regular))
  have ha' := (hm.step (front_inj e.alphabet.1 f.wide) hl hs)
  have hc := (hp.keep (record_ok e.data h₁ (f.cursor i) (σ l))).weaken
    (le_refl (stepW m k f.w)) (show _ ≤ f.heat j from le_max_left ..)
  by_cases hn : k ∣ i+1
  · simp only [Lanes.applyAt,Gear.fresh,hn,ite_true]
    have hh := hc.seq (reset_ok he.data f.fast f.ambient f.batch)
    refine ⟨_,_,hh.weaken le_rfl (max_le le_rfl (le_max_right ..)),he.blank,?_⟩
    rwa [Book.blank_flat,Book.flat_record hv]
  simp only [Lanes.applyAt,Gear.fresh,hn,ite_false,add_zero]
  refine ⟨_,_,hc,⟨he,?_⟩,?_⟩
  · intro p ha
    rw [Bridge.Storage.succ_remainder f.positive hn] at ha
    exact (e.free p (by omega)).record (by
      intro h'
      have : p.val = i%k := congrArg Fin.val h'
      omega)
  rwa [Book.flat_record hv]

theorem Covers.motion (ha : Covers a G S) (f : Gear d m k) (σ : Fin 6 → Fin m)
    (i : ℕ) (J : Finset (Fin 6)) (hi : i+J.card ≤ 12*m) :
    ∃ p, f.Paid G S σ i J p := by
  induction J using Finset.induction_on generalizing i with
  | empty =>
    refine ⟨.arg,?_⟩
    intro K _ _ g h j z c C b u D M e hm
    simp only [Finset.card_empty,Nat.add_zero,Nat.sub_self]
    refine ⟨_,_,(Cost.arg e.data.all).weaken le_rfl ?_,e,hm⟩
    exact (Book.appendH_ge k (Book.factorH j)).trans
      (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))
  | @insert l J hl ih =>
    rw [Finset.card_insert_of_notMem hl] at hi
    obtain ⟨q,hq⟩ := ih (i+1) (by omega)
    refine ⟨(Lanes.applyAt a f σ J l i).seq q,?_⟩
    intro K _ _ g h j z c C b u D M e hm
    obtain ⟨u',D',hc,he,hm'⟩ := ha.applyAt f e hm hl (by omega)
    obtain ⟨u'',D'',hc',he',hm''⟩ := hq he hm'
    rw [Finset.card_insert_of_notMem hl,show i+(J.card+1) = i+1+J.card by omega]
    refine ⟨_,_,(hc.seq hc').weaken ?_ (max_le le_rfl le_rfl),he',hm''⟩
    have := f.elapsed_succ i
    have := f.elapsed_mono (Nat.le_add_right (i+1) J.card)
    omega

end Rank2.Audit.Lanes
