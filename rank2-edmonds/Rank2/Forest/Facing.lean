import Rank2.Forest.Spawn
import Rank2.Forest.Mix
import Rank2.Online.Address

/-!
# Exterior request selection
For a two-site trigger only the tree edges and diagonal slots need
inspection. The branch chooses an actual move, determinant and the
columns witnessing that determinant. The linear combination in the
existence argument never has to be computed.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Micro
open Internal Bundle Circuit Transfer Pencil Run Code Palette Duo

structure Face (m : ℕ) where
  i : Fin m
  j : Fin m
  s : Fin m
  r : Fin m
  f : Bool
  g : Bool
  mode : Bool
  w : Choice

variable {K J T : Type} [Field K] {m d : ℕ} {i j r s : Fin m}
    {P : Palette m J T K} {C : Mid m K} {b : Right m K}
    {z : Fin d → K} {t : Fin m → K} {c e : J} {B : Support m} {U : Tree B}
    {u : Face m} {v : K}

def sites (U : Tree B) : List (Fin m × Fin m) :=
  (Online.ordered (Finset.univ.filter fun i => B i)).flatMap fun i =>
    [(i,i),(U.parent i,i),(i,U.parent i)]

theorem sites_length (U : Tree B) : (sites U).length = 3*count B := by
  simp [sites,List.length_flatMap,count,Nat.mul_comm]

theorem in_sites : (s,r) ∈ sites U ↔ B s = true ∧ B r = true ∧ U.Side s r := by
  simp only [sites,List.mem_flatMap,Online.mem_ordered,Finset.mem_filter,Finset.mem_univ,
    true_and,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨hi,hi,.inl rfl⟩
    · exact ⟨U.stays _ hi,hi,.inr (.inr rfl)⟩
    · exact ⟨hi,U.stays _ hi,.inr (.inl rfl)⟩
  · rintro ⟨hs,hr,h⟩
    rcases h with h|h|h
    · exact ⟨r,hr,.inl ⟨h,rfl⟩⟩
    · exact ⟨s,hs,.inr (.inr ⟨rfl,h.symm⟩)⟩
    · exact ⟨r,hr,.inr (.inl ⟨h.symm,rfl⟩)⟩

abbrev Options := Bool × Bool × Bool × Choice

def options : List Options :=
  [false,true] ×ˢ ([false,true] ×ˢ ([false,true] ×ˢ choices))

@[simp] theorem in_options (o : Options) : o ∈ options := by
  rcases o with ⟨f,g,s,w⟩
  cases f <;> cases g <;> cases s <;> simp [options,in_choices]

def side (U : Tree B) (i j : Fin m) : List (Face m) :=
  if B j then [] else
  (sites U).flatMap fun (s,r) => options.map fun a =>
    ⟨i,j,s,r,a.1,a.2.1,a.2.2.1,a.2.2.2⟩

theorem side_length (U : Tree B) (i j : Fin m) :
    (side U i j).length ≤ 5400*count B := by
  have h : options.length = 1800 := by
    simp [options,List.length_product]
  cases he : B j
  · simp [side,he,List.length_flatMap,h,sites_length,Nat.mul_comm]
    omega
  · simp [side,he]

structure Face.On (U : Tree B) (u : Face m) : Prop where
  outer : B u.j = false
  near : B u.s = true
  first : B u.r = true
  link : U.Side u.s u.r

theorem on_side (h : u ∈ side U i j) : u.On U ∧ u.i = i ∧ u.j = j := by
  cases he : B j
  · simp only [side,he,Bool.false_eq_true,↓reduceIte,List.mem_flatMap,
      List.mem_map,in_options,true_and] at h
    obtain ⟨⟨s,r⟩,hs,_,rfl⟩ := h
    exact ⟨⟨he,(in_sites.mp hs).1,(in_sites.mp hs).2.1,(in_sites.mp hs).2.2⟩,rfl,rfl⟩
  · simp [side,he] at h

theorem on_faces (h : u ∈ side U i j ++ side U j i) :
    u.On U ∧ pairMask i j u.i = true ∧ pairMask i j u.j = true := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨ho,rfl,rfl⟩ := on_side h
    exact ⟨ho,by simp [pairMask],by simp [pairMask]⟩
  · obtain ⟨ho,rfl,rfl⟩ := on_side h
    exact ⟨ho,by simp [pairMask],by simp [pairMask]⟩

def Face.request (c e : J) (u : Face m) : Request m J T :=
  witness c e u.i u.j u.s u.r u.f u.g u.mode u.w

theorem at_side (hd : 15 ≤ d) (hz : Function.Injective z) (hj : B j = false)
    (he : Exposes U (probe P c + v • probe P e) P.C j i t) :
    ∃ u ∈ side U i j, Request.Success hd z P (Face.request c e u) := by
  obtain ⟨s,r,hs,hr,ht,f,g,mode,w,hu⟩ := exposure hd hz he
  refine ⟨⟨i,j,s,r,f,g,mode,w⟩,?_,hu⟩
  rw [side,ite_eq_right (by simp [hj])]
  exact List.mem_flatMap.mpr ⟨(s,r),in_sites.mpr ⟨hs,hr,ht⟩,
    List.mem_map.mpr ⟨(f,g,mode,w),by simp,rfl⟩⟩

theorem at_faces (hd : 15 ≤ d) (hz : Function.Injective z)
    (he : Trigger U (probe P c + v • probe P e) P.C i j t) :
    ∃ u ∈ side U i j ++ side U j i, Request.Success hd z P (Face.request c e u) := by
  rcases he with ⟨hi,he⟩|⟨hj,he⟩
  · obtain ⟨u,hu,hh⟩ := at_side hd hz hi he
    exact ⟨u,List.mem_append.mpr (.inr hu),hh⟩
  · obtain ⟨u,hu,hh⟩ := at_side hd hz hj he
    exact ⟨u,List.mem_append.mpr (.inl hu),hh⟩

end Rank2.Forest.Micro
