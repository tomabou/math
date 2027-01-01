import FastLDMI.Egret.Fill

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Egret
open Global.Finder Arms Polar Reef Crag Ibis
noncomputable section
variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x y : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d t : Finset U}
    {L : Ledger U V K} {e z : Ink U V K} {P R Z : List (Ink U V K)}
    {pick : Ink U V K → Finset U}
variable {g₀ : Rules S B f q h k p L pick} [DecidableEq K]
variable {J A : List U} {tag : Ink U V K → U}
variable {b : Labels k Z J tag} {τ : Labels k L.entries J tag}
    {ρ : U → ℤ} {m : Heavy.Machine U K} {γ n c N : ℕ} {w₀ : Axis U}
    {T : Folio U V K} {Y : List (Stub U V)}
variable {D : List U} {v : Pool k Z A} {o : List.Forall₂ (Match n) Z Y}
open Pulse


theorem fit (k : U) (o : List.Forall₂ (Match n) Z Y) (r : Z.Nodup)
    (j : A.length = (special Z).length) :
    ∃ tag, Fits Z A (assign k Y A).val tag := by
  induction o generalizing A with
  | nil =>
    have t : A = [] := List.length_eq_zero_iff.mp j
    exact ⟨fun _ => k,by simp,t.symm,rfl⟩
  | @cons e s Z Y b m ih =>
    obtain ⟨v,d⟩ := List.nodup_cons.mp r
    cases p : e.name with
    | none =>
      have a : A.length = (special Z).length+1 := by simpa [Crag.special,p] using j
      cases A with
      | nil => simp at a
      | cons i A =>
        rw [assign_none (b.1.trans p)]
        obtain ⟨tag,h⟩ := ih d (A:=A) (by simpa using a)
        simpa only [p,Option.isNone_none,if_true] using
          h.extend v i (fun j t => by rw [p] at t;contradiction)
    | some i =>
      have a : A.length = (special Z).length := by simpa [Crag.special,p] using j
      rw [assign_some (b.1.trans p)]
      obtain ⟨tag,h⟩ := ih d a
      simpa only [p,Option.isNone_some,Bool.false_eq_true,if_false] using
        h.extend v i (fun j t => Option.some.inj (p.symm.trans t))

theorem Fits.cover (g : Fits Z A D tag) (i : U) :
    i ∈ Z.map tag ↔ i ∈ A ++ names Z := by
  rw [List.mem_append,← g.spare,names_mem]
  constructor
  · intro m
    obtain ⟨e,v,rfl⟩ := List.mem_map.mp m
    cases p : e.name with
    | none => exact .inl (List.mem_map_of_mem (by simp [Crag.special,p,v]))
    | some j => exact .inr ⟨e,v,by rw [g.keep _ v _ p];exact p⟩
  rintro (y|⟨e,m,n⟩)
  · obtain ⟨e,v,rfl⟩ := List.mem_map.mp y
    exact List.mem_map_of_mem (List.mem_of_mem_filter v)
  exact List.mem_map.mpr ⟨e,m,g.keep _ m _ n⟩

include w g₀

theorem numbered (v : Pool k L.entries A) (o : List.Forall₂ (Match n) L.entries Y) :
    ∃ tag, Labels k L.entries (k::A) tag ∧
      (special L.entries).map tag = A ∧ L.entries.map tag = (assign k Y A).val := by
  obtain ⟨tag,g⟩ := fit k o g₀.useful.distinct (pool_length (w:=w) (g₀:=g₀) v)
  have e (i : U) := (g.cover i).trans (pool_union (g₀:=g₀) v i)
  refine ⟨tag,⟨?_,e,g.keep,?_,List.nodup_cons.mpr ⟨?_,v.nd⟩,List.mem_cons_self⟩,g.spare,g.rows⟩
  · apply no_dup
    have a : (L.entries.map tag).toFinset = univ.erase k := by
      ext i;rw [List.mem_toFinset,e];simp
    rw [a,List.length_map,card_erase_of_mem (mem_univ k),card_univ,
      ← Rules.length (w:=w) (g₀:=g₀)]
    omega
  · intro i
    rw [List.mem_cons,v.mem]
    refine ⟨fun h => by by_contra f;exact h (.inr ⟨fun t => h (.inl t),f⟩),?_⟩
    rintro m (x|x)
    · exact (g₀.named _ m).2.2.1 x
    exact x.2 m
  exact fun y => ((v.mem _).mp y).1 rfl

end
end FastLDMI.Egret
