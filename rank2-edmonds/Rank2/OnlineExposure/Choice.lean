import Rank2.OnlineExposure.Batch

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

section
variable [DecidableEq K]

theorem Catalog.chosen (C : Catalog) (ha : Lanes.Covers a₀ G S) (z' : Samples → K)
    (he : ∀ p : Fin (Device.count m),
      (∃ s, Fast.value ((C.layout a₀ σ T l₀ p).poly M z') s ≠ 0) →
      Fast.value ((C.layout a₀ σ T l₀ p).poly M z') t ≠ 0) :
    Chosen G S M σ T z' l₀ t := by
  have hk (p : Device.Key m) (s : K)
      (hs : (Lanes.requests a₀ σ T l₀ p).atValue M z' s ≠ 0) :
      (Lanes.requests a₀ σ T l₀ p).atValue M z' t ≠ 0 := by
    obtain ⟨u,hu⟩ := C.key_surjective m p
    have h := he u
    simp only [layout,hu,Slice.value] at h
    exact h ⟨s,hs⟩
  refine ⟨?_,fun f θ s => hk (.inr θ,f) s⟩
  intro p hp f
  obtain ⟨i,rfl⟩ := ha p hp
  have hz : ∀ θ, mesh ∅ z' θ = 0 := by intro θ;ext j;simp [mesh]
  simpa only [Lanes.requests,Slice.atValue,hz,Bridge.spike,guardTest] using hk (.inl i,f) 0

end

structure Matches (E : Engine) (f : Gear d m k) : Prop where
  pick : f.pick = E.pick d m
  mult : f.mult = E.mult m k

namespace Engine
variable (E : Engine)

noncomputable def choose (k : ℕ) (hd : Enough d) (a : Lanes.Data m) (σ : Fin 6 → Fin m)
    (T : Finset (Fin 6)) (l : Fin 6) :=
  (Device.batch (E.table.layout a σ T l) k hd).seq (E.pick d m)

def chooseEC (k : ℕ) (hd : Enough d) (a : Lanes.Data m) (σ : Fin 6 → Fin m)
    (T : Finset (Fin 6)) (l : Fin 6) :
    EC (E.choose k hd a σ T l) permit 528 :=
  ((batchEC E.table a σ T l k hd).seq (E.pickEC d m)).up (by decide)

noncomputable def update (k : ℕ) (hk : 0 < k) (hd : Enough d) (a : Lanes.Data m)
    (σ : Fin 6 → Fin m) (T : Finset (Fin 6)) (l : Fin 6) (i : ℕ) : Gear.RunWindow d m k :=
  (E.choose k hd a σ T l).keep (recordF d (⟨i%k,Nat.mod_lt _ hk⟩ : Fin k) (σ l))

def updateEC (k : ℕ) (hk : 0 < k) (hd : Enough d) (a : Lanes.Data m)
    (σ : Fin 6 → Fin m) (T : Finset (Fin 6)) (l : Fin 6) (i : ℕ) :
    EC (E.update k hk hd a σ T l i) permit 800 :=
  ((E.chooseEC k hd a σ T l).keep
    (recordEC d (⟨i%k,Nat.mod_lt _ hk⟩ : Fin k) (σ l))).up (by decide)

noncomputable def applyAt (k : ℕ) (hk : 0 < k) (hd : Enough d) (a : Lanes.Data m)
    (σ : Fin 6 → Fin m) (T : Finset (Fin 6)) (l : Fin 6) (i : ℕ) : Gear.RunWindow d m k :=
  if k ∣ i+1 then (E.update k hk hd a σ T l i).seq (resetF d (E.mult m k))
  else E.update k hk hd a σ T l i

def applyAtEC (k : ℕ) (hk : 0 < k) (hd : Enough d) (a : Lanes.Data m)
    (σ : Fin 6 → Fin m) (T : Finset (Fin 6)) (l : Fin 6) (i : ℕ) :
    EC (E.applyAt k hk hd a σ T l i) permit 1024 :=
  (EC.branchI (t:=k ∣ i+1)
    (fun _ => (E.updateEC k hk hd a σ T l i).seq (E.resetEC d m k))
    (fun _ => E.updateEC k hk hd a σ T l i)).up (by decide)

end Engine

variable [DecidableEq K]

theorem Matches.choose (he : Matches E f) (ha : Lanes.Covers a₀ G S)
    {h : ℕ} (e : Device.Data g h z u₀ D₀) (σ : Fin 6 → Fin m) (J : Finset (Fin 6)) (l : Fin 6) :
    Yields g (E.choose k f.wide a₀ σ J l) (entry z u₀ D₀)
      (fun s => s ∈ Set.range z ∧ Chosen G S D₀.flat σ J (front z f.wide) l s)
      (chooseW m k f.w) (chooseH f.P m k h) := by
  let F := E.table.layout a₀ σ J l
  have h₀ := batch_ok e F f.wide
  obtain ⟨s,hs,hx,ht⟩ := f.ok K g h (sliceH k h) z
    (fun p => (F p).poly D₀.flat (front z f.wide)) e.symbols h₀.low.2
  have hb : height g s ≤ h := by
    obtain ⟨i,rfl⟩ := hx
    exact e.symbols.2 i
  rw [Engine.choose,←he.pick]
  exact ⟨s,⟨Code.seq_meets h₀.run hs,hb.trans ((sub_ge k _).trans (le_max_left ..))⟩,
    hx,E.table.chosen ha _ ht⟩


end Program

end Rank2.OnlineExposure
