import Rank2.OnlineExposure.Choice
import Rank2.Online.Descend

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut Expose Expose.Play Expose.Device OnlineInner Audit Expose.Polys 
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}


namespace Program
variable [Field K] {g : Gauge K} {z : Fin d → K} {u₀ : Fin m → K} {D₀ : Book m k K}
  {G : Roads m} {S : Schedule m} {a₀ : Lanes.Data m} {M : Surface m K}
  {σ : Fin 6 → Fin m} {T : Finset (Fin 6)} {l₀ : Fin 6} {t : K}
  {E : Engine} {f : Gear d m k}

namespace Engine
variable (E : Engine)

noncomputable def motion (k : ℕ) (hk : 0 < k) (hd : Enough d) (a : Lanes.Data m)
    (σ : Fin 6 → Fin m) : List (Fin 6) → ℕ → Gear.RunWindow d m k
  | [],_ => .arg
  | l::T,i => (E.applyAt k hk hd a σ T.toFinset l i).seq (motion k hk hd a σ T (i+1))

def motionEC (k : ℕ) (hk : 0 < k) (hd : Enough d) (a : Lanes.Data m)
    (σ : Fin 6 → Fin m) (T : List (Fin 6)) (i : ℕ) :
    EC (E.motion k hk hd a σ T i) permit (T.length*1025+1) :=
  descendList (P:=fun S : List (Fin 6) => ∀ j : ℕ,
    EC (E.motion k hk hd a σ S j) permit (S.length*1025+1))
    (fun _ _ => EC.arg)
    (fun l L more j => by
      rw [motion,List.length_cons,Nat.succ_mul]
      exact ((E.applyAtEC k hk hd a σ L.toFinset l j).seq (more () (j+1))).up
        (by omega)) T i

end Engine

theorem Matches.applyAt [DecidableEq K] (e₀ : Matches E f) (ha : Lanes.Covers a₀ G S)
    {c₀ : Left m K} {C : Mid m K} {b₀ : Right m K} {h : ℕ}
    (e : Device.State g h j z c₀ C b₀ i u₀ D₀)
    (hm : Advance G S σ M D₀.flat (insert l₀ T)) (hl : l₀ ∉ T) (hi : i < 12*m) :
    ∃ u' D', Cost g (E.applyAt k f.positive f.wide a₀ σ T l₀ i) (entry z u₀ D₀) (entry z u' D')
      (stepW m k f.w + f.fresh i) (f.heat j) ∧ Device.State g h j z c₀ C b₀ (i+1) u' D' ∧
      Advance G S σ M D'.flat T := by
  obtain ⟨s,hp,hr,hs⟩ := e₀.choose ha e.data σ T l₀
  have h₁ : height g s ≤ Book.factorH j := by
    obtain ⟨p,rfl⟩ := hr
    exact e.data.symbols.2 p
  have hv := e.free (f.cursor i) le_rfl
  have he := e.change hi hv hr (Transfer.of_regular hs.regular)
    (hm.tiny.zero (Transfer.of_regular hs.regular))
  have ha' := hm.step (front_inj e.alphabet.1 f.wide) hl hs
  have hc := (hp.keep (record_ok e.data h₁ (f.cursor i) (σ l₀))).weaken
    (le_refl (stepW m k f.w)) (show _ ≤ f.heat j from le_max_left ..)
  by_cases hn : k ∣ i+1
  · simp only [Engine.applyAt,Gear.fresh,hn,ite_true,←e₀.mult]
    have hh := hc.seq (reset_ok he.data f.fast f.ambient f.batch)
    refine ⟨_,_,hh.weaken le_rfl (max_le le_rfl (le_max_right ..)),he.blank,?_⟩
    rwa [Book.blank_flat,Book.flat_record hv]
  simp only [Engine.applyAt,Gear.fresh,hn,ite_false,add_zero]
  refine ⟨_,_,hc,⟨he,?_⟩,?_⟩
  · intro p ha
    rw [Bridge.Storage.succ_remainder f.positive hn] at ha
    exact (e.free p (by omega)).record (by
      intro h'
      have : p.val = i%k := congrArg Fin.val h'
      omega)
  rwa [Book.flat_record hv]

theorem Matches.motion (e₀ : Matches E f) (ha : Lanes.Covers a₀ G S) (σ : Fin 6 → Fin m)
    (i : ℕ) (T : List (Fin 6)) (hT : T.Nodup) (hi : i+T.length ≤ 12*m) :
    f.Paid G S σ i T.toFinset (E.motion k f.positive f.wide a₀ σ T i) := by
  induction T generalizing i with
  | nil =>
    intro K _ _ g h j z c C b u D M e hm
    simp only [List.toFinset_nil,Finset.card_empty,Nat.add_zero,Nat.sub_self]
    refine ⟨_,_,(Cost.arg e.data.all).weaken le_rfl ?_,e,hm⟩
    exact (Book.appendH_ge k (Book.factorH j)).trans
      (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))
  | cons l T ih =>
    rw [List.length_cons] at hi
    obtain ⟨hl,hT⟩ := List.nodup_cons.mp hT
    have hl' : l ∉ T.toFinset := by simpa using hl
    rw [List.toFinset_cons]
    intro K _ _ g h j z c C b u D M e hm
    obtain ⟨u',D',hc,he,hm'⟩ := e₀.applyAt ha e hm hl' (by omega)
    obtain ⟨u'',D'',hc',he',hm''⟩ := ih (i+1) hT (by omega) he hm'
    rw [Finset.card_insert_of_notMem hl',show i+(T.toFinset.card+1) = i+1+T.toFinset.card by omega]
    refine ⟨_,_,(hc.seq hc').weaken ?_ (max_le le_rfl le_rfl),he',hm''⟩
    have := f.elapsed_succ i
    have := f.elapsed_mono (Nat.le_add_right (i+1) T.toFinset.card)
    omega


end Program

end Rank2.OnlineExposure
