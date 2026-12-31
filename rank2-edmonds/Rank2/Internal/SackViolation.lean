import Rank2.Internal.SackBoundary

/-! Interface between a failed two-way test and displacement.
The live rows needed for one move remain valid for the other. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Rank2.Prime (Edge H gap clean Silent)
open Pulse (Rigid)
open Bag (Live)
open Transfer Pencil Bundle
variable {m n : ℕ} {K : Type} [Field K]
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {W : Cells m K} {f : Fin m → Fin m} {σ τ : Fin n → Fin m}
    {p : Fin m → Fin m} {d : Bool}
    {i j : Fin n} {x y z r u t v k l : Fin m}

theorem Pivots.rotate (h : Pivots W f p) (q : Bag.Partition (Edge W) f)
    (hw : Cut.Alternates W) (e : f u ≠ f t)
    (hs : Safe W f p u) (hr : Safe W f p t) (hc : Check W f p u t) :
    Check W f p t u := by
  have hv : (Cut.web W hw).Fits (p (f t)) (f t) u t := hc
  have h₁ : (Cut.web W hw).Fits (p (f u)) (f u) (f t) u :=
    hs (by rw [q.stable]; exact e.symm) (q.live _)
  have h₂ : (Cut.web W hw).Fits (p (f t)) (f t) (f u) t :=
    hr (by rw [q.stable]; exact e) (q.live _)
  exact (hv.extend h₂ (h₁.transpose (h.edge q u))).transpose
    ((Cut.web W hw).symm (h.edge q u))

structure Break (W : Cells m K) (f p : Fin m → Fin m) (u t k l : Fin m) : Prop where
  dark : ¬Live (Edge W) f t
  out : f u ≠ f t
  left : f k ≠ f t
  right : f l = f t
  ku : Edge W k u
  tl : Edge W t l
  fail : ¬Check W f p u t
  kt : Check W f p k t
  ul : Check W f p u l
  kl : Check W f p k l
  lk : Check W f p l k
  safeK : Safe W f p k
  safeL : Safe W f p l

theorem Column.extract (q : Bag.Partition (Edge W) f) (hp : Pivots W f p)
    (hw : Cut.Alternates W) (hg : Pairs W f p) (hs : Stage W f p d)
    (hc : Column W f p d t l) (hr : Row W f p d t u k) :
    Break W f p u t k l := by
  obtain ⟨⟨ht,_⟩,he,hn⟩ := hc
  obtain ⟨⟨ut,hu,gh⟩,g,kt,hk,hkt⟩ := hr
  have lt := dormant ht he
  have check (v) (e : f v ≠ f t) (hv : d = true → Live (Edge W) f v) : Check W f p v l := by
    have ev : f v ≠ f l := by rw [lt]; exact e
    by_cases w : Live (Edge W) f l
    · cases d
      · exact hp.flip q hw ev (hs rfl _) (hs rfl _) w
      exact hg ev (hv rfl) w
    exact by_contra fun z => hn ⟨w,v,ev,hv,z⟩
  have sk : Safe W f p k := by
    cases d
    · exact hs rfl k
    exact hg.safe (hk rfl)
  have sl : Safe W f p l := by
    intro v e hv
    exact check v (by rwa [lt] at e) (fun _ => hv)
  have kl := check k kt hk
  exact ⟨ht,ut,kt,lt,g,he,gh,hkt,check u ut hu,kl,
    hp.rotate q hw (by rw [lt]; exact kt) sk sl kl,sk,sl⟩

theorem Frame.failed (h : Frame W f σ) (hp : Pivots W f p) (hw : Cut.Alternates W)
    (ha : Cut.Atomic (Cut.web W hw) Set.univ) (hn : ¬Naji.Prime (Edge W))
    (hg : Pairs W f p) : ∃ u t k l, Break W f p u t k l := by
  have choose (d) (hs : Stage W f p d) (he : ∃ t, Blocked W f p d t) :
      ∃ u t k l, Break W f p u t k l := by
    obtain ⟨t,l,hc⟩ := h.column he
    obtain ⟨u,k,hr⟩ := h.row hp hw hs hc.1
    exact ⟨u,t,k,l,hc.extract h.part hp hw hg hs hr⟩
  by_cases he : ∃ t, Blocked W f p true t
  · exact choose true (by simp [Stage]) he
  have hs := Stage.false_of_absent hg (not_exists.mp he)
  exact choose false hs (h.blocked hp hw ha hn hs)

theorem Break.reveal (hb : Break (Rect.normal a C b) f p u t k l)
    (h : Frame (Rect.normal a C b) f σ) (hp : Pivots (Rect.normal a C b) f p)
    (hv : Expose.Reveal) (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    {s : Support m} (hz : Vanishes a C b s 0)
    (hx : s (p (f t)) = true) (hr : s (f t) = true) (hu : s u = true)
    (ht : s t = true) (hk : s k = true) (hh : s l = true) :
    Expose.Minor a C b (p (f t)) (f t) u t k l := by
  have h₁ := hb.ul
  have h₂ := hb.kl
  rw [Check,hb.right] at h₁ h₂
  exact hv hl ha hz hx hr hu ht hk hh (hp.edge h.part t) hb.ku hb.tl
    (by_contra fun e => hb.dark ⟨k,hb.left,e⟩) hb.fail hb.kt h₁ h₂

theorem Break.no_quiet (hb : Break (Rect.normal a C b) f p u t k l)
    (h : Frame (Rect.normal a C b) f σ) (hp : Pivots (Rect.normal a C b) f p)
    (hv : Expose.Reveal) (hz : Vanishes a C b (Support.all m) 0) (ha : Active a b (Support.all m))
    (hq : Plain.Quiet a C b) : False := by
  obtain ⟨L,_,g,v,w,S,hr,hm⟩ := hb.reveal h hp hv hz.local_conditions ha hz rfl rfl rfl rfl rfl rfl
  have hf := hz.local_conditions.framed ha
  have drop (i) (hi : f i ≠ f t) : hit a C b i t = 0 := by
    rw [hf.hit C rfl rfl]
    exact by_contra fun e => hb.dark ⟨i,hi,h.graph.symm e⟩
  have h₁ := hq g hr u t (drop u hb.out)
  have h₂ := hq g hr (p (f t)) t (drop _ (by rw [(hp _).1]; exact h.graph.ne (hp.edge h.part t)))
  apply hm
  rw [h₁,h₂,mul_zero,zero_mul]

end Rank2.Internal.Sack
