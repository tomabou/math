import Rank2.Internal.CrownRoots

/-! Interpret the final panel on the original star. A repeated slot
leaves room for the center. A four-site path requires no additional
slot, by the two mixed equations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Crown
open Set Rank2.Internal.Star Pencil Transfer
open Rank2.Prime (clean Silent)
open Rank2.Internal.Star.Board (resolves_zero amp_zero)

variable {m : ℕ} {K : Type} [Field K] {W : Cells m K} {k i j p q : Fin m}
    {a : Left m K} {C : Mid m K} {b : Right m K}
    {s : Slots m} {d : Names m}

def repeated (s : Slots m) := s 0 = s 3 ∨ s 1 = s 3
def trim (k : Fin m) (s : Slots m) :=
  if s 0 = s 3 ∨ s 1 = s 3 then ![s 0,s 1,s 2,k] else s

theorem trim_covers (k : Fin m) (e : repeated s) :
    insert k (range s) ⊆ range (trim k s) := by
  unfold repeated at e
  rw [trim,ite_eq_left e]
  rintro i (rfl|⟨x,rfl⟩)
  · exact ⟨3,rfl⟩
  fin_cases x
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · rcases e with he|he
    · exact ⟨0,he⟩
    · exact ⟨1,he⟩

theorem reject (hc : Strong W k) (hd : Draft (leaf W k) (leaves k) d)
    (hv : Paint (leaf W k) (leaves k)) (ht : Panel.Located (leaf W k) (leaves k) s)
    (hs : Silent (clean W) (Cut.included (range (trim k s)))) : False := by
  have e : ¬repeated s := not_or.mpr ⟨ht.path.iq.ne (hv.scalar _ ht.one),
    ht.path.jq.ne (hv.scalar _ ht.two)⟩
  unfold repeated at e
  rw [trim,ite_eq_right e] at hs
  have w (i : Fin 4) : Cut.included (range s) (s i) = true :=
    (Cut.mem_included _ _).mpr ⟨i,rfl⟩
  have he := hc.spectrum hv ht.one ht.two ht.three ht.four ht.path hs (w 0) (w 1) (w 2) (w 3)
  have a := hc.colors hv
  have t : Embedded (leaf W k) (leaves k) (range d) :=
    ⟨range_subset_iff.mpr hd.sub,fun _ _ _ _ hn => hc.separate hv.toSound hn⟩
  have r : Outer (leaf W k) (leaves k) true (d 0) (d 1) :=
    ⟨hd.initial.red,hc.separate hv.toSound hd.red⟩
  have f : Outer (leaf W k) (leaves k) false (d 2) (d 3) :=
    ⟨hd.initial.blue,hc.separate hv.toSound hd.blue⟩
  exact hd.failure (a.criteria t (hd.sub 0) (hd.sub 1) (hd.sub 2) (hd.sub 3) r f
    (ht.spec a (hd.sub 0) (hd.sub 1) (hd.sub 2) (hd.sub 3) r f he))

theorem short (hm : Many K) (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    (hc : Center (Rect.normal a C b) k) (e : repeated s)
    (hb : Broken (expand (table (Rect.normal a C b) k)) C
      (Star.weight (Rect.normal a C b) k)⁻¹ k s) :
    ¬Sealed a C b (range (trim k s)) := by
  intro hz
  let A := expand (table (Rect.normal a C b) k)
  let c := Star.weight (Rect.normal a C b) k
  have hw := hc.portal (hl.framed ha) (C := C) rfl
  have hs : Resolves A (scales (amp 0 c)) 0 := by
    rw [amp_zero]; exact resolves_zero A
  have hk : k ∉ range s := by rintro ⟨x,w⟩; exact hb.1 x w
  have he := hw.solid hm (resolves_zero C) hs (by simp) hk
    (by
      have h := Vanishes.mono hz (Cut.included_mono (trim_covers k e)) 0
      simpa [Sealed,advance,moveL,moveR] using h)
  exact hb.2 (by simpa [advance] using he)

theorem verdict (hm : Rich K) (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    (hc : Strong (Rect.normal a C b) k)
    (hd : Draft (leaf (Rect.normal a C b) k) (leaves k) d ∨
      Panel.Bad (leaf (Rect.normal a C b) k) (leaves k) (d 0) (d 1))
    (hf : Panel.Fault (leaf (Rect.normal a C b) k) (leaves k) s) :
    ¬Sealed a C b (range (trim k s)) := by
  have hv : AllLive (expand (table (Rect.normal a C b) k)) k :=
    fun _ hi => hc.spokes.hub.live hi
  rcases hf with ⟨i,j,rfl,hb⟩|⟨i,t,j,rfl,hi,hj,ht,u,he⟩|⟨hp,hq⟩
  · exact short hm.many hl ha hc.toCenter (.inr rfl) (hb.broken hm.many hv)
  · exact short hm.many hl ha hc.toCenter (.inl rfl) (broken_wedge hm hv hi hj ht he)
  · rcases hd with hd|⟨hi,hj,hd|hd⟩
    · exact fun hz => reject hc hd hp hq (Rank2.Prime.silent hl ha hz)
    · exact (hd.ne (hp.scalar _ hi) rfl).elim
    · exact (hd (hp.proper _ hi _ hj)).elim

end Rank2.Internal.Crown
