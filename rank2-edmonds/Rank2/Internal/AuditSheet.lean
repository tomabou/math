import Rank2.Internal.AuditLanes

/-! Feed a fixed sheet into the existing costed polynomial producer.
The only reindexing maps here are independent of the observations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Lanes
open Internal Expose Expose.Play Expose.Device
open scoped Classical

variable {m i j d k w h : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {z : Fin d → K} {u : Fin m → K} {D : Book m k K}
    {G : Roads m} {S : Schedule m} {a : Data m} {M : Surface m K}
    {σ : Fin 6 → Fin m} {J : Finset (Fin 6)} {l : Fin 6} {t : K}

def requests (a : Data m) (σ : Fin 6 → Fin m) (J : Finset (Fin 6)) (l : Fin 6) :
    Key m → Slice m
  | (.inl p,s) => ⟨(read a p).aug (σ l),∅,(fun _ => ⟨0,Nat.succ_pos _⟩),5,s⟩
  | (.inr θ,s) => ⟨σ,J,θ,l,s⟩

def layout (a : Data m) (σ : Fin 6 → Fin m) (J : Finset (Fin 6)) (l : Fin 6) :
    Fin (count m) → Slice m :=
  fun p => requests a σ J l ((Fintype.equivFin (Key m)).symm p)

theorem Covers.chosen (ha : Covers a G S) (z' : Samples → K)
    (he : ∀ p : Fin (count m), (∃ s, Fast.value ((layout a σ J l p).poly M z') s ≠ 0) →
      Fast.value ((layout a σ J l p).poly M z') t ≠ 0) :
    Chosen G S M σ J z' l t := by
  have hk (p : Key m) (s : K) (hs : (requests a σ J l p).atValue M z' s ≠ 0) :
      (requests a σ J l p).atValue M z' t ≠ 0 := by
    have h := he ((Fintype.equivFin (Key m)) p)
    simp only [layout,Equiv.symm_apply_apply,Slice.value] at h
    exact h ⟨s,hs⟩
  refine ⟨?_,fun f θ s => hk (.inr θ,f) s⟩
  intro p hp f
  obtain ⟨i,rfl⟩ := ha p hp
  have hz : ∀ θ, mesh ∅ z' θ = 0 := by intro θ; ext j; simp [mesh]
  simpa only [requests,Slice.atValue,hz,Bridge.spike,guardTest] using hk (.inl i,f) 0

def select (f : Gear d m k) (a : Data m) (σ : Fin 6 → Fin m) (J : Finset (Fin 6)) (l : Fin 6) :=
  (batch (layout a σ J l) k f.wide).seq f.pick

theorem Covers.select (ha : Covers a G S) (f : Gear d m k)
    (e : Device.Data g h z u D) (σ : Fin 6 → Fin m) (J : Finset (Fin 6)) (l : Fin 6) :
    Yields g (Lanes.select f a σ J l) (entry z u D)
      (fun s => s ∈ Set.range z ∧ Chosen G S D.flat σ J (front z f.wide) l s)
      (chooseW m k f.w) (chooseH f.P m k h) := by
  let F := layout a σ J l
  have h₀ := batch_ok e F f.wide
  obtain ⟨s,hs,hx,ht⟩ := f.ok K g h (sliceH k h) z
    (fun p => (F p).poly D.flat (front z f.wide)) e.symbols h₀.low.2
  have hb : height g s ≤ h := by
    obtain ⟨i,rfl⟩ := hx
    exact e.symbols.2 i
  exact ⟨s,⟨Code.seq_meets h₀.run hs,hb.trans ((sub_ge k _).trans (le_max_left ..))⟩,
    hx,ha.chosen _ ht⟩

end Rank2.Audit.Lanes
