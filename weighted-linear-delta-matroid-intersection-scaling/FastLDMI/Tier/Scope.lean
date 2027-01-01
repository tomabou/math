import FastLDMI.Tier.Replace

/-!
# Transporting constrained alternatives through a branch

A constrained test is inherited by the combined table, by the block
on equal prices of a packet, and by a positive change of prices. The
restriction can describe a different observation mask in every child.
-/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle
noncomputable section

variable {V I K : Type} [Field K] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I]
  {g : V → I} {T : Table.Tables g K} {a : Heads g}
  {S : Table V K} {h : V} {J : Finset V} {q : V → ℤ} {P E : Rep V K}
  {A : Prop} {D : Finset V → Prop} {v f r : V → K} {B : Matrix V V K}
  {M : ∀ i, Finset (Part g i) → Prop} {R : Family g K} {l : ℤ}

abbrev emptyPlane (V K : Type) [Field K] [DecidableEq V] : Rep V K := graph ∅ 0

def Includes (S : Table V K) (D : Finset V → Prop) (h : V) (P : Rep V K) :=
  ∀ r, Tests P h r → ∃ Q, Allows S D Q ∧ Tests Q h r

theorem Includes.act (s : ∀ i, (T i).Good (a i))
    (alt : Alt B) (k : Respects (-(Table.join g T).q) (Table.join g T).q B)
    (u : Ready (Table.join g T).q h f) (c : ∀ i, Covers (T i) (M i) (a i) (R i)) :
    Includes (Table.node g T B h f) (allParts g M) h
      (fuse h (exactRow (Table.join g T).q h f) (tight (Table.join g T).q B) * direct g R) := by
  intro r t
  obtain ⟨Q,q,v⟩ := replace_test s c (tight_alt alt _) u.exact.unit t
  obtain ⟨J,j,m,w⟩ := Allows.join (fun i => (s i).toSafe) q
  have z := w.act (fuse_price u alt k)
  rw [fuse_lead u alt k] at z
  exact ⟨_,⟨J,j,m,z⟩,v⟩

theorem Includes.extend (d : Includes S D h P) (ok : S.Ordinary) (pos : 0 < l)
    (plane : Plane E) (ray : Ray h v E) (x : ∀ r, Tests E h r → Tests P h r) :
    Covers (S.rise h l) D h E := by
  refine ⟨plane,⟨v,ray⟩,?_⟩
  intro r t
  obtain ⟨Q,⟨J,j,m,w⟩,u⟩ := d _ (x _ t)
  obtain ⟨U,y,z⟩ := (ok.uptest j pos w).mp u
  exact ⟨_,⟨J,j,m,y⟩,z⟩

theorem Includes.packet {F : Frontier.Packet V K}
    (d : Includes S D F.initial P) (z : F.Valid S.q) :
    Includes (F.apply S) D F.hub (F.exactMap S.q * P) := by
  intro r t
  obtain ⟨Q,⟨J,j,m,w⟩,u⟩ := d _ ((z.test _ _).mp t)
  exact ⟨_,⟨J,j,m,z.exact w⟩,(z.test _ _).mpr u⟩

theorem empty_join (g : V → I) :
    Same (direct g fun i => emptyPlane (Part g i) K) (emptyPlane V K) := by
  have cut0 (i : I) : cut g i ∅ = ∅ := by ext; simp
  simpa [emptyPlane,cut0] using (Bundle.coordinate (K := K) g ∅)

theorem branch (s : ∀ i, (T i).Good (a i))
    (alt : Alt B) (k : Respects (-(Table.join g T).q) (Table.join g T).q B)
    (u : Ready (Table.join g T).q h f) (pos : 0 < l)
    (c : ∀ i, Covers (T i) (M i) (a i) (emptyPlane _ _)) :
    Covers ((Table.node g T B h f).rise h l) (allParts g M) h (emptyPlane V K) := by
  have d := Includes.act s alt k u c
  have ok : (Table.node g T B h f).Ordinary :=
    (Table.ordinary_join (fun i => (s i).toOrdinary)).act
      (fuse_count u.unit alt) (fuse_price u alt k)
  apply d.extend ok pos (coord_plane _) (vertical_ray K h)
  intro r t
  rw [((empty_join g).map _).tests,← (Port.empty_fuse (tight_alt alt _) u.exact.unit).tests]
  exact t

theorem root {t : Finset V} (s : ∀ i, (T i).Good (a i))
    (w : (Table.join g T).Root t B)
    (c : ∀ i, Covers (T i) (M i) (a i) (R i))
    (u : Shows (slide (tight (flipPrice (Table.join g T).q t) B) * turn K t * direct g R) ∅) :
    ∃ J, (Table.join g T).legal J ∧ allParts g M J ∧
      Shows (((Table.join g T).close t B).state J) ∅ ∧
      (Table.join g T).fee J = cost (Table.join g T).q t := by
  have b := (slide_iso (tight_alt w.alt (flipPrice (Table.join g T).q t))).mul (turn_iso K t)
  rw [← apart_horizontal _ (b.map (Bundle.plane (fun i => (c i).plane))),b.pull] at u
  obtain ⟨Q,q,k⟩ := replace s c (b.inv.map (coord_plane _)) u
  obtain ⟨J,j,m,e⟩ := Allows.join (fun i => (s i).toSafe) q
  rw [← b.pull,apart_horizontal _ (b.map e.plane)] at k
  exact ⟨J,j,m,(w.exact j).mpr ⟨_,e,k⟩⟩

theorem root_empty (s : ∀ i, (T i).Good (a i))
    (w : (Table.join g T).Root ∅ B)
    (c : ∀ i, Covers (T i) (M i) (a i) (emptyPlane _ _)) :
    ∃ J, (Table.join g T).legal J ∧ allParts g M J ∧
      Shows (((Table.join g T).close ∅ B).state J) ∅ ∧ (Table.join g T).fee J = 0 := by
  have u := root s w c
  rw [((empty_join g).map _).test] at u
  simpa [emptyPlane,close_coord,cost] using u

end
end FastLDMI.Tier
