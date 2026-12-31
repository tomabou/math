import Rank2.Forest.Guide

/-! Either a short list of path comparisons contains a disagreement,
or the guide already applies. When the source and target are later
contracted differently the masked version applies to the same pair. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal

structure Lead (m : ℕ) (J : Type) where
  sites : List (Fin m)
  accept : Guide m J

variable {m : ℕ} {J K H : Type} [Field K] {B D : Support m} {T : Tree B}
    {a : Left m K} {b : Right m K} {C : Mid m K} {R : Matrix (Line m) J K}
    {i j : Fin m} {p q : Line m} {G : Guide m J} {F : Atlas m H} {L : Lead m J}

structure Double (D B : Support m) (a : Left m K) (C : Mid m K) (b : Right m K)
    (R : Matrix (Line m) J K) (G : Guide m J) : Prop where
  first : B G.i = true
  left : D G.i = true
  right : D G.j = true
  raw : Miss a C b R G.probes G.i G.j
  masked : Miss (a*mask B K) C b R G.probes G.i G.j

theorem Double.record (h : Double D B a C b R G) : Record D B a C b R G.i G.j :=
  ⟨h.first,h.left,h.right,h.raw.breach,h.masked.breach⟩

theorem Double.inside (hd : Inside B D) (hi : B G.i = true) (hj : B G.j = true)
    (h : Miss a C b R G.probes G.i G.j) : Double D B a C b R G :=
  ⟨hi,hd _ hi,hd _ hj,h,h.replace (by rw [row_masked,hi]; rfl) (by rw [row_masked,hj]; rfl)⟩

structure Lead.Valid (D : Support m) (T : Tree B) (a : Left m K)
    (C : Mid m K) (b : Right m K) (R : Matrix (Line m) J K) (L : Lead m J) : Prop where
  length : L.sites.length ≤ 3
  inside : ∀ i ∈ L.sites, B i = true
  clear : ∀ x : K, (∀ i ∈ L.sites, row a i = x • row (T.predicted C b) i) →
    Double D B a C b R L.accept

def Lead.selected (p q : Line m) : Lead m J :=
  ⟨[p.1,q.1],⟨p.1,p.1,only none⟩⟩

def Lead.excluded (B : Support m) (p : Line m) (G : Guide m J) : Lead m J :=
  ⟨p.1 :: G.i :: if B G.j then [G.j] else [],G⟩

theorem Directs.checks (h : Directs D T C b R G) (hd : Inside B D)
    (hp : B p.1 = true) (hn : a () p ≠ 0) :
    Lead.Valid D T a C b R (Lead.excluded B p G) := by
  constructor
  · cases hB : B G.j <;> simp [Lead.excluded,hB]
  · intro i hi
    simp only [Lead.excluded,List.mem_cons] at hi
    rcases hi with rfl|rfl|hi
    · exact hp
    · exact h.first
    cases he : B G.j
    · simp [he] at hi
    · obtain rfl := (by simpa [he] using hi : i = G.j)
      exact he
  · intro x hx
    have hx' : x ≠ 0 := by
      intro he
      have hh := hx p.1 (by simp [Lead.excluded])
      rw [he,zero_smul] at hh
      exact hn (congrArg (fun z => z () p.2) hh)
    have hi := hx G.i (by simp [Lead.excluded])
    have hj (he : B G.j = true) := hx G.j (by simp [Lead.excluded,he])
    exact ⟨h.first,hd _ h.first,h.second,h.fail _ x hx' hi hj,
      h.fail _ x hx' (by rw [row_masked,h.first]; exact hi)
        (fun he => by rw [row_masked,he]; exact hj he)⟩

variable [Fintype H]

theorem Atlas.Valid.check_selected (h : F.Valid C b R) {u : F.Chosen}
    (hp : F.set u p.1 = true) (hn : (a * F.Q C b) () p ≠ 0) :
    Lead.Valid F.active (F.tree u) a C b R (Lead.selected p (F.outPivot u)) := by
  constructor
  · simp [Lead.selected]
  · intro i hi
    simp only [Lead.selected,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl
    · exact hp
    · exact (h.pivot u).1
  intro x hx
  exfalso
  apply hn
  let A := (F.tree u).predicted C b
  let q := F.outPivot u
  have he (r : Line m) (hr : r.1 ∈ [p.1,q.1]) : a () r = x * A () r :=
    congrArg (fun z : Cov K => z () r.2) (hx _ hr)
  rw [h.active_entry (t := u) hp,he p (by simp),he q (by simp)]
  change x * A () p - x * A () q * (A () q)⁻¹ * A () p = 0
  have hv : A () q ≠ 0 := (h.pivot u).2
  rw [mul_assoc x,mul_inv_cancel₀ hv,mul_one,sub_self]

theorem Atlas.Valid.check_excluded (h : F.Valid C b R) {u : H}
    (hp : F.set u p.1 = true) (hn : (a * F.Q C b) () p ≠ 0)
    (hu : F.selected u = false) (he : Directs F.active (F.tree u) C b R G) :
    Lead.Valid F.active (F.tree u) a C b R (Lead.excluded (F.set u) p G) :=
  he.checks (h.inside u) hp (by rw [h.raw_entry hu hp] at hn; exact hn)

end Rank2.Forest
