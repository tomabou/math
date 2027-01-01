import FastLDMI.Arms.TF.Engine

/-! # Contiguous layout of one child -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {n m l o c : ℕ}
    {F : Book V K m} {E : Engine V K} {U : List (Entry V K)}
    {P L R : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {d : Fin n → Finset V}
    {a b w : Finset (Fin n)} {i j : Fin n} {C : Board (Fin n) K}

variable {pos : Fin m → Fin n}

structure Positions (l : ℕ) (X : Band (Fin n) V K) (pos : Fin m → Fin n) : Prop where
  cap : X.cap.val = l
  via : ∀ i, i ∈ X.via ↔ l < i.val ∧ i.val ≤ l+m
  atSlot : ∀ k, (pos k).val = l+m-k.val

namespace Positions
omit [Fintype V] [DecidableEq V] [Field K]

theorem full (e : Positions l X pos) (i : Fin n) :
    i ∈ X.full ↔ l ≤ i.val ∧ i.val < l+(m+1) := by
  rw [Band.full,mem_insert,e.via,Fin.ext_iff,e.cap];omega

theorem sep (e : Positions l X pos) : X.cap ∉ X.via := by
  rw [e.via,e.cap];omega

theorem hit (e : Positions l X pos) (i : Fin n) :
    i ∈ X.via ↔ ∃ k, pos k = i := by
  rw [e.via]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨⟨l+m-i.val,by omega⟩,Fin.ext (by rw [e.atSlot];simp;omega)⟩
  rintro ⟨k,rfl⟩
  rw [e.atSlot];omega

theorem anti (e : Positions l X pos) : StrictAnti pos := by
  intro i j h
  rw [Fin.lt_def,e.atSlot,e.atSlot]
  omega

theorem sub (e : Positions l X pos) : l+m+1 ≤ n := by
  by_cases h : 0 < m
  · have x := (pos ⟨0,h⟩).isLt
    rw [e.atSlot] at x
    simpa using x
  have z := X.cap.isLt
  rw [e.cap] at z
  omega

theorem exists_pos (a : l+(m+1) ≤ n) (A : Site V K) :
    ∃ X : Band (Fin n) V K, ∃ pos : Fin m → Fin n, X.site = A ∧ Positions l X pos :=
  ⟨⟨A,univ.filter (fun i => l < i.val ∧ i.val ≤ l+m),⟨l,by omega⟩⟩,
   fun k => ⟨l+m-k.val,by omega⟩,rfl,rfl,fun _ => by simp,fun _ => rfl⟩

end Positions

omit [Fintype V] in
theorem install (e : Positions l X pos) (F : Book V K m)
    (v : Fin n → V → K) (d : Fin n → Finset V) :
    ∃ v' d', Place F v' d' X pos ∧
      (∀ i : Fin n, l+(m+1) ≤ i.val → v' i = v i ∧ d' i = d i) := by
  classical
  let j : X.via → Fin m := fun i => ((e.hit _).mp i.property).choose
  have good (i : X.via) : pos (j i) = i.val := ((e.hit _).mp i.property).choose_spec
  let w i := if h : i ∈ X.via then F.arm (j ⟨i,h⟩)
             else if i = X.cap then X.site.base else v i
  let r i := if h : i ∈ X.via then F.pick (j ⟨i,h⟩) else d i
  have y (k) : pos k ∈ X.via := (e.hit _).mpr ⟨k,rfl⟩
  have z (k) : j ⟨pos k,y k⟩ = k := e.anti.injective (good _)
  refine ⟨w,r,⟨e.anti,e.hit,e.sep,by simp [w,e.sep],fun k => by simp [w,y k,z],
    fun k => by simp [r,y k,z]⟩,?_⟩
  intro i k
  have r' : i ∉ X.via := by rw [e.via];omega
  have h : i ≠ X.cap := by rw [Ne,Fin.ext_iff,e.cap];omega
  simp [w,r,r',h]

end FastLDMI.Arms.TF
