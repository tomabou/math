import FastLDMI.Crane.Cells

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Crane
open Global.Finder Arms Polar Star
noncomputable section
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d e : Finset U} {l : List U}
variable {r : Fin l.length → U} {t : Plan S h l r} {y z : Fin l.length} {u v : Finset (V l)}


variable {D : Finset Bool}
include w t

theorem upper_cell {b c : Points U} (u : Only S d)
    (n : (way S h).high b) (m : c ∈ axes D d) :
    (way S h).arrow b c =
    duplicate (hub S l) (form l r B) (lift l f) (lift l g) (embed l b) (embed l c) := by
  obtain ⟨i,rfl,e⟩ := Track.high_at n
  obtain ⟨y,g₀,_⟩ := tag_ghost (S:=S) ((Plan.present (t:=t)).mpr e)
  rw [← g₀]
  exact high_cell (w:=w) (t:=t) u y m

theorem wire_cell (u : Only S d) (b : Points U) (m : b ∈ axes D d)
    (c : Points U) (n : c ∈ axes D d) :
    (way S h).wire (duplicate S.hub B f g) b c =
    duplicate (hub S l) (form l r B) (lift l f) (lift l g) (embed l b) (embed l c) := by
  rw [Track.wire]
  split
  · exact upper_cell (w:=w) (t:=t) u (by assumption) n
  split
  · rw [(duplicate_alt (hub S l) (alt_form l r w.alt) (lift l f) (lift l g)).skew]
    exact congrArg Neg.neg (upper_cell (w:=w) (t:=t) u (by assumption) m)
  exact low_cell (t:=t) (by assumption) (by assumption)

theorem wired (u : Only S d) (D : Finset Bool) (g : U → K) :
    Reg (duplicate (hub S l) (form l r B) (lift l f) (lift l g)) (axes D (native l d)) ↔
      (way S h).Prefix d ∧ Reg (duplicate S.hub B f g) (axes D ((way S h).top d)) := by
  rw [← embed_eq,reg_image (embed_inj l) (wire_cell (w:=w) (t:=t) u),
    Track.reg_iff (duplicate_alt _ w.alt _ _) (copies S h B f g)]

def sets (S : Slots U) (l : List U) (d : Finset U) := Port.spread (hub S l) (native l d)

theorem probe (u : Only S d) (g : U → K) :
    Port.Distinct (hub S l) (native l d) ∧
      KernelTest (form l r B) (sets S l d) (lift l f) (lift l g) ↔
    (way S h).Prefix d ∧ S.Success B f ((way S h).top d) g := by
  have v := wired (w:=w) (t:=t) u univ g
  rw [Port.pack_probes (hub S l),Port.packed,Port.probes_reg] at v
  rw [← Drift.complete]
  exact v

end
end FastLDMI.Crane
