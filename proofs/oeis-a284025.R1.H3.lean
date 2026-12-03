import OMAReductions.R_oeis_a284025_R1

import Mathlib

/-! Rule 782 on its finite light cone through time 32 and the resulting initial coefficients. -/


namespace A284025

private def rowAt (rows : List ℕ) (y : ℤ) : ℕ :=
  if y < -32 ∨ 32 < y then 0
  else (rows[(y + 32).toNat]?.getD 0) % 2 ^ 65

private def cellAt (rows : List ℕ) (x y : ℤ) : Bool :=
  if x < -32 ∨ 32 < x then false
  else (rowAt rows y).testBit (x + 32).toNat

private def initialBoard : List ℕ :=
  (List.range 65).map (fun j => if j = 32 then 2 ^ 32 else 0)

private def stepRow (rows : List ℕ) (y : ℤ) : ℕ :=
  let old := rowAt rows y
  let left := old <<< 1
  let right := old >>> 1
  let above := rowAt rows (y + 1)
  let below := rowAt rows (y - 1)
  let occupied := (left ||| right) ||| (above ||| below)
  let multiple := (left &&& right) ||| (above &&& below) |||
    ((left ||| right) &&& (above ||| below))
  let four := left &&& right &&& above &&& below
  ((occupied ^^^ multiple) ||| four ||| (old ^^^ (old &&& occupied))) % (2 ^ 65)

private def stepBoard (rows : List ℕ) : List ℕ :=
  (List.range 65).map (fun (y : ℕ) => stepRow rows ((y : ℤ) - 32))

/-- Packed row certificates, ordered by time and lower-to-upper coordinate. -/
private def board : ℕ → List ℕ
  | 0 => initialBoard
  | 1 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0x100000000, 0x380000000, 0x100000000, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 2 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0x100000000, 0x100000000, 0x7c0000000, 0x100000000, 0x100000000,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 3 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0x100000000,
    0x380000000, 0x440000000, 0xd60000000, 0x440000000, 0x380000000,
    0x100000000, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 4 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0x100000000, 0x100000000,
    0x280000000, 0x440000000, 0x1930000000, 0x440000000, 0x280000000,
    0x100000000, 0x100000000, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 5 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0x100000000, 0x380000000, 0x100000000,
    0x280000000, 0x1550000000, 0x3bb8000000, 0x1550000000, 0x280000000,
    0x100000000, 0x380000000, 0x100000000, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 6 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0x100000000, 0x100000000, 0x7c0000000, 0x100000000,
    0x1390000000, 0x17d0000000, 0x7ffc000000, 0x17d0000000, 0x1390000000,
    0x100000000, 0x7c0000000, 0x100000000, 0x100000000, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 7 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0x100000000, 0x380000000, 0x440000000, 0xd60000000, 0x1450000000,
    0x3938000000, 0x4384000000, 0xd7d6000000, 0x4384000000, 0x3938000000,
    0x1450000000, 0xd60000000, 0x440000000, 0x380000000, 0x100000000,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 8 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0x100000000,
    0x100000000, 0x280000000, 0x440000000, 0x920000000, 0x1ef0000000,
    0x2928000000, 0x4924000000, 0x197d3000000, 0x4924000000, 0x2928000000,
    0x1ef0000000, 0x920000000, 0x440000000, 0x280000000, 0x100000000,
    0x100000000, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 9 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0x100000000, 0x380000000,
    0x100000000, 0x280000000, 0x540000000, 0x920000000, 0x1bb0000000,
    0x2108000000, 0x14825000000, 0x3bd7b800000, 0x14825000000, 0x2108000000,
    0x1bb0000000, 0x920000000, 0x540000000, 0x280000000, 0x100000000,
    0x380000000, 0x100000000, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 10 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0x100000000, 0x100000000, 0x7c0000000,
    0x100000000, 0x380000000, 0x540000000, 0x820000000, 0x1390000000,
    0x12109000000, 0x14825000000, 0x7ed6fc00000, 0x14825000000, 0x12109000000,
    0x1390000000, 0x820000000, 0x540000000, 0x380000000, 0x100000000,
    0x7c0000000, 0x100000000, 0x100000000, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 11 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0x100000000, 0x380000000, 0x440000000, 0xd60000000,
    0x440000000, 0x380000000, 0x540000000, 0xaa0000000, 0x116d1000000,
    0x3a92b800000, 0x45834400000, 0xd654d600000, 0x45834400000, 0x3a92b800000,
    0x116d1000000, 0xaa0000000, 0x540000000, 0x380000000, 0x440000000,
    0xd60000000, 0x440000000, 0x380000000, 0x100000000, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 12 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0x100000000, 0x100000000, 0x280000000, 0x440000000, 0x1930000000,
    0x440000000, 0x280000000, 0x7c0000000, 0x10ee1000000, 0x11c71000000,
    0x2b93a800000, 0x4701c400000, 0x192549300000, 0x4701c400000, 0x2b93a800000,
    0x11c71000000, 0x10ee1000000, 0x7c0000000, 0x280000000, 0x440000000,
    0x1930000000, 0x440000000, 0x280000000, 0x100000000, 0x100000000,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 13 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0x100000000,
    0x380000000, 0x100000000, 0x280000000, 0x1550000000, 0x3bb8000000,
    0x1550000000, 0x280000000, 0x10281000000, 0x38443800000, 0x10921000000,
    0x29392800000, 0x15644d500000, 0x3b8d63b80000, 0x15644d500000, 0x29392800000,
    0x10921000000, 0x38443800000, 0x10281000000, 0x280000000, 0x1550000000,
    0x3bb8000000, 0x1550000000, 0x280000000, 0x100000000, 0x380000000,
    0x100000000, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 14 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0x100000000, 0x100000000,
    0x7c0000000, 0x100000000, 0x1390000000, 0x17d0000000, 0x7ffc000000,
    0x17d0000000, 0x11291000000, 0x10281000000, 0x7c547c00000, 0x10921000000,
    0x139293900000, 0x17e44fd00000, 0x7f9933fc0000, 0x17e44fd00000, 0x139293900000,
    0x10921000000, 0x7c547c00000, 0x10281000000, 0x11291000000, 0x17d0000000,
    0x7ffc000000, 0x17d0000000, 0x1390000000, 0x100000000, 0x7c0000000,
    0x100000000, 0x100000000, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 15 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0x100000000, 0x380000000, 0x440000000,
    0xd60000000, 0x1450000000, 0x3938000000, 0x4384000000, 0xd7d6000000,
    0x14285000000, 0x3b83b800000, 0x45294400000, 0xd654d600000, 0x144924500000,
    0x391291380000, 0x43a54b840000, 0xd71bb1d60000, 0x43a54b840000, 0x391291380000,
    0x144924500000, 0xd654d600000, 0x45294400000, 0x3b83b800000, 0x14285000000,
    0xd7d6000000, 0x4384000000, 0x3938000000, 0x1450000000, 0xd60000000,
    0x440000000, 0x380000000, 0x100000000, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 16 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0x100000000, 0x100000000, 0x280000000, 0x440000000,
    0x920000000, 0x1ef0000000, 0x2928000000, 0x4924000000, 0x96d2000000,
    0x1caa7000000, 0x2ec6e800000, 0x4729c400000, 0x92549200000, 0x1ec926f00000,
    0x295395280000, 0x49a7cb240000, 0x1961ff0d30000, 0x49a7cb240000, 0x295395280000,
    0x1ec926f00000, 0x92549200000, 0x4729c400000, 0x2ec6e800000, 0x1caa7000000,
    0x96d2000000, 0x4924000000, 0x2928000000, 0x1ef0000000, 0x920000000,
    0x440000000, 0x280000000, 0x100000000, 0x100000000, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 17 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0x100000000, 0x380000000, 0x100000000, 0x280000000, 0x540000000,
    0x920000000, 0x1bb0000000, 0x2108000000, 0x4924000000, 0xbc7a000000,
    0x18ee3000000, 0x24444800000, 0x53299400000, 0x92549200000, 0x1b8823b00000,
    0x21d117080000, 0x148a38a250000, 0x3be17d0fb8000, 0x148a38a250000, 0x21d117080000,
    0x1b8823b00000, 0x92549200000, 0x53299400000, 0x24444800000, 0x18ee3000000,
    0xbc7a000000, 0x4924000000, 0x2108000000, 0x1bb0000000, 0x920000000,
    0x540000000, 0x280000000, 0x100000000, 0x380000000, 0x100000000,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 18 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0x100000000,
    0x100000000, 0x7c0000000, 0x100000000, 0x380000000, 0x540000000,
    0x820000000, 0x1390000000, 0x2008000000, 0x4ba4000000, 0xa92a000000,
    0x126c9000000, 0x25454800000, 0x59ab3400000, 0x8654c200000, 0x132829900000,
    0x120d116090000, 0x14aa10aa50000, 0x7eb17d1afc000, 0x14aa10aa50000, 0x120d116090000,
    0x132829900000, 0x8654c200000, 0x59ab3400000, 0x25454800000, 0x126c9000000,
    0xa92a000000, 0x4ba4000000, 0x2008000000, 0x1390000000, 0x820000000,
    0x540000000, 0x380000000, 0x100000000, 0x7c0000000, 0x100000000,
    0x100000000, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 19 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0x100000000, 0x380000000,
    0x440000000, 0xd60000000, 0x440000000, 0x380000000, 0x540000000,
    0xaa0000000, 0x16d0000000, 0x2828000000, 0x5ab4000000, 0xa92a000000,
    0x12289000000, 0x25454800000, 0x58ee3400000, 0xa4544a00000, 0x1172829d10000,
    0x3a8739c2b8000, 0x45aa44ab44000, 0xd6115510d6000, 0x45aa44ab44000, 0x3a8739c2b8000,
    0x1172829d10000, 0xa4544a00000, 0x58ee3400000, 0x25454800000, 0x12289000000,
    0xa92a000000, 0x5ab4000000, 0x2828000000, 0x16d0000000, 0xaa0000000,
    0x540000000, 0x380000000, 0x440000000, 0xd60000000, 0x440000000,
    0x380000000, 0x100000000, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 20 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0x100000000, 0x100000000, 0x280000000,
    0x440000000, 0x1930000000, 0x440000000, 0x280000000, 0x7c0000000,
    0xee0000000, 0x1c70000000, 0x3838000000, 0x729c000000, 0xad6a000000,
    0x12aa9000000, 0x25454800000, 0x78ee3c00000, 0x10e4544e10000, 0x11daaab710000,
    0x2b9729d3a8000, 0x472ac6a9c4000, 0x19211111093000, 0x472ac6a9c4000, 0x2b9729d3a8000,
    0x11daaab710000, 0x10e4544e10000, 0x78ee3c00000, 0x25454800000, 0x12aa9000000,
    0xad6a000000, 0x729c000000, 0x3838000000, 0x1c70000000, 0xee0000000,
    0x7c0000000, 0x280000000, 0x440000000, 0x1930000000, 0x440000000,
    0x280000000, 0x100000000, 0x100000000, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 21 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0x100000000, 0x380000000, 0x100000000, 0x280000000,
    0x1550000000, 0x3bb8000000, 0x1550000000, 0x280000000, 0x280000000,
    0x440000000, 0x820000000, 0x1290000000, 0x628c000000, 0x87c2000000,
    0x12ee9000000, 0x25c74800000, 0x1028ee2810000, 0x38447c4438000, 0x108eaae210000,
    0x291f29f128000, 0x1567bd7bcd5000, 0x3b81139103b800, 0x1567bd7bcd5000, 0x291f29f128000,
    0x108eaae210000, 0x38447c4438000, 0x1028ee2810000, 0x25c74800000, 0x12ee9000000,
    0x87c2000000, 0x628c000000, 0x1290000000, 0x820000000, 0x440000000,
    0x280000000, 0x280000000, 0x1550000000, 0x3bb8000000, 0x1550000000,
    0x280000000, 0x100000000, 0x380000000, 0x100000000, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 22 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0x100000000, 0x100000000, 0x7c0000000, 0x100000000, 0x1390000000,
    0x17d0000000, 0x7ffc000000, 0x17d0000000, 0x1290000000, 0x280000000,
    0x440000000, 0xaa0000000, 0x56d4000000, 0x600c000000, 0x8282000000,
    0x12449000000, 0x1065834c10000, 0x1028442810000, 0x7c4428447c000, 0x1084824210000,
    0x1394a28a539000, 0x17ed17d16fd000, 0x7f80038003fc00, 0x17ed17d16fd000, 0x1394a28a539000,
    0x1084824210000, 0x7c4428447c000, 0x1028442810000, 0x1065834c10000, 0x12449000000,
    0x8282000000, 0x600c000000, 0x56d4000000, 0xaa0000000, 0x440000000,
    0x280000000, 0x1290000000, 0x17d0000000, 0x7ffc000000, 0x17d0000000,
    0x1390000000, 0x100000000, 0x7c0000000, 0x100000000, 0x100000000,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 23 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0x100000000,
    0x380000000, 0x440000000, 0xd60000000, 0x1450000000, 0x3938000000,
    0x4384000000, 0xd7d6000000, 0x4284000000, 0x3838000000, 0x1290000000,
    0x440000000, 0x4ee4000000, 0xd456000000, 0x2448000000, 0x8282000000,
    0x1052449410000, 0x38c5834638000, 0x4429452844000, 0xd646aac4d6000, 0x14485c74245000,
    0x391eaaaaf13800, 0x43a916d12b8400, 0xd700010001d600, 0x43a916d12b8400, 0x391eaaaaf13800,
    0x14485c74245000, 0xd646aac4d6000, 0x4429452844000, 0x38c5834638000, 0x1052449410000,
    0x8282000000, 0x2448000000, 0xd456000000, 0x4ee4000000, 0x440000000,
    0x1290000000, 0x3838000000, 0x4284000000, 0xd7d6000000, 0x4384000000,
    0x3938000000, 0x1450000000, 0xd60000000, 0x440000000, 0x380000000,
    0x100000000, 0, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 24 => [
    0, 0, 0, 0, 0,
    0, 0, 0, 0x100000000, 0x100000000,
    0x280000000, 0x440000000, 0x920000000, 0x1ef0000000, 0x2928000000,
    0x4924000000, 0x196d3000000, 0x4aa4000000, 0x2c68000000, 0x1290000000,
    0x5454000000, 0x6eec000000, 0x19013000000, 0x2c68000000, 0x104c286410000,
    0x1052449410000, 0x2994825328000, 0x44a9c72a44000, 0x9343ef8592000, 0x1eca7c7ca6f000,
    0x295abefab52800, 0x49a914512b2400, 0x19600010000d300, 0x49a914512b2400, 0x295abefab52800,
    0x1eca7c7ca6f000, 0x9343ef8592000, 0x44a9c72a44000, 0x2994825328000, 0x1052449410000,
    0x104c286410000, 0x2c68000000, 0x19013000000, 0x6eec000000, 0x5454000000,
    0x1290000000, 0x2c68000000, 0x4aa4000000, 0x196d3000000, 0x4924000000,
    0x2928000000, 0x1ef0000000, 0x920000000, 0x440000000, 0x280000000,
    0x100000000, 0x100000000, 0, 0, 0,
    0, 0, 0, 0, 0]
  | 25 => [
    0, 0, 0, 0, 0,
    0, 0, 0x100000000, 0x380000000, 0x100000000,
    0x280000000, 0x540000000, 0x920000000, 0x1bb0000000, 0x2108000000,
    0x14925000000, 0x3bc7b800000, 0x14ee5000000, 0x2448000000, 0x5294000000,
    0xd456000000, 0x13ab9000000, 0x39293800000, 0x1052c69410000, 0x38ecaa6e38000,
    0x1153459510000, 0x2b148251a8000, 0x54a8822a54000, 0x93c9ef2792000, 0x1b8b783da3b000,
    0x21d296d2970800, 0x148ad15516a2500, 0x3be00038000fb80, 0x148ad15516a2500, 0x21d296d2970800,
    0x1b8b783da3b000, 0x93c9ef2792000, 0x54a8822a54000, 0x2b148251a8000, 0x1153459510000,
    0x38ecaa6e38000, 0x1052c69410000, 0x39293800000, 0x13ab9000000, 0xd456000000,
    0x5294000000, 0x2448000000, 0x14ee5000000, 0x3bc7b800000, 0x14925000000,
    0x2108000000, 0x1bb0000000, 0x920000000, 0x540000000, 0x280000000,
    0x100000000, 0x380000000, 0x100000000, 0, 0,
    0, 0, 0, 0, 0]
  | 26 => [
    0, 0, 0, 0, 0,
    0, 0x100000000, 0x100000000, 0x7c0000000, 0x100000000,
    0x380000000, 0x540000000, 0x820000000, 0x1390000000, 0x12009000000,
    0x14ba5000000, 0x7e92fc00000, 0x146c5000000, 0x12449000000, 0x5ab4000000,
    0x8442000000, 0x13ab9000000, 0x103d297810000, 0x1072449c10000, 0x7cfcee7e7c000,
    0x1153c79510000, 0x3a548254b8000, 0x54a8282a54000, 0x82c8aa2682000, 0x1329d017299000,
    0x120d38283960900, 0x14aad37d96aa500, 0x7eb00038001afc0, 0x14aad37d96aa500, 0x120d38283960900,
    0x1329d017299000, 0x82c8aa2682000, 0x54a8282a54000, 0x3a548254b8000, 0x1153c79510000,
    0x7cfcee7e7c000, 0x1072449c10000, 0x103d297810000, 0x13ab9000000, 0x8442000000,
    0x5ab4000000, 0x12449000000, 0x146c5000000, 0x7e92fc00000, 0x14ba5000000,
    0x12009000000, 0x1390000000, 0x820000000, 0x540000000, 0x380000000,
    0x100000000, 0x7c0000000, 0x100000000, 0x100000000, 0,
    0, 0, 0, 0, 0]
  | 27 => [
    0, 0, 0, 0, 0,
    0x100000000, 0x380000000, 0x440000000, 0xd60000000, 0x440000000,
    0x380000000, 0x540000000, 0xaa0000000, 0x116d1000000, 0x3a82b800000,
    0x45ab4400000, 0xd692d600000, 0x44284400000, 0x3a44b800000, 0x15ef5000000,
    0xa44a000000, 0x1012aa9010000, 0x381729d038000, 0x4422448844000, 0xd6d46c56d6000,
    0x4502828144000, 0x3a54aa54b8000, 0x55e86c2f54000, 0xa240aa048a000, 0x11728d01629d100,
    0x3a87322899c2b80, 0x45aad76dd6ab440, 0xd61000100010d60, 0x45aad76dd6ab440, 0x3a87322899c2b80,
    0x11728d01629d100, 0xa240aa048a000, 0x55e86c2f54000, 0x3a54aa54b8000, 0x4502828144000,
    0xd6d46c56d6000, 0x4422448844000, 0x381729d038000, 0x1012aa9010000, 0xa44a000000,
    0x15ef5000000, 0x3a44b800000, 0x44284400000, 0xd692d600000, 0x45ab4400000,
    0x3a82b800000, 0x116d1000000, 0xaa0000000, 0x540000000, 0x380000000,
    0x440000000, 0xd60000000, 0x440000000, 0x380000000, 0x100000000,
    0, 0, 0, 0, 0]
  | 28 => [
    0, 0, 0, 0, 0x100000000,
    0x100000000, 0x280000000, 0x440000000, 0x1930000000, 0x440000000,
    0x280000000, 0x7c0000000, 0x10ee1000000, 0x11c71000000, 0x2b83a800000,
    0x4729c400000, 0x192d69300000, 0x44aa4400000, 0x2e44e800000, 0x1f6df000000,
    0x100a44a010000, 0x1030aa1810000, 0x281729d028000, 0x44a2c68a44000, 0x192d4285693000,
    0x47028281c4000, 0x2e55ab54e8000, 0x7768442ddc000, 0x10e244aa448e100, 0x11d8ad016a37100,
    0x2b97222889d3a80, 0x472ad54556a9c40, 0x1921000100010930, 0x472ad54556a9c40, 0x2b97222889d3a80,
    0x11d8ad016a37100, 0x10e244aa448e100, 0x7768442ddc000, 0x2e55ab54e8000, 0x47028281c4000,
    0x192d4285693000, 0x44a2c68a44000, 0x281729d028000, 0x1030aa1810000, 0x100a44a010000,
    0x1f6df000000, 0x2e44e800000, 0x44aa4400000, 0x192d69300000, 0x4729c400000,
    0x2b83a800000, 0x11c71000000, 0x10ee1000000, 0x7c0000000, 0x280000000,
    0x440000000, 0x1930000000, 0x440000000, 0x280000000, 0x100000000,
    0x100000000, 0, 0, 0, 0]
  | 29 => [
    0, 0, 0, 0x100000000, 0x380000000,
    0x100000000, 0x280000000, 0x1550000000, 0x3bb8000000, 0x1550000000,
    0x280000000, 0x10281000000, 0x38443800000, 0x10821000000, 0x29292800000,
    0x15628d500000, 0x3ba7cbb80000, 0x155ef5500000, 0x24444800000, 0x101b29b010000,
    0x382a44a838000, 0x1064aa4c10000, 0x2895295228000, 0x155a2c68b55000, 0x3ba542854bb800,
    0x15302c68195000, 0x2cd5295668000, 0x103329452998100, 0x384a46aac4a4380, 0x1088a9012a22100,
    0x291d2a28a971280, 0x1567ad55556bcd50, 0x3b810003800103b8, 0x1567ad55556bcd50, 0x291d2a28a971280,
    0x1088a9012a22100, 0x384a46aac4a4380, 0x103329452998100, 0x2cd5295668000, 0x15302c68195000,
    0x3ba542854bb800, 0x155a2c68b55000, 0x2895295228000, 0x1064aa4c10000, 0x382a44a838000,
    0x101b29b010000, 0x24444800000, 0x155ef5500000, 0x3ba7cbb80000, 0x15628d500000,
    0x29292800000, 0x10821000000, 0x38443800000, 0x10281000000, 0x280000000,
    0x1550000000, 0x3bb8000000, 0x1550000000, 0x280000000, 0x100000000,
    0x380000000, 0x100000000, 0, 0, 0]
  | 30 => [
    0, 0, 0x100000000, 0x100000000, 0x7c0000000,
    0x100000000, 0x1390000000, 0x17d0000000, 0x7ffc000000, 0x17d0000000,
    0x11291000000, 0x10281000000, 0x7c447c00000, 0x10aa1000000, 0x1396d3900000,
    0x17c007d00000, 0x7fe28ffc0000, 0x175455d00000, 0x1124444910000, 0x1011ab1010000,
    0x7c2a44a87c000, 0x1044aa4410000, 0x13895295239000, 0x17d22c6897d000, 0x7fa542854bfc00,
    0x17102c6811d000, 0x113cd5295679100, 0x101129452910100, 0x7c4a47abc4a47c0, 0x1082a9012a82100,
    0x1394d2a28a965390, 0x17ed2d57d5696fd0, 0x7f800003800003fc, 0x17ed2d57d5696fd0, 0x1394d2a28a965390,
    0x1082a9012a82100, 0x7c4a47abc4a47c0, 0x101129452910100, 0x113cd5295679100, 0x17102c6811d000,
    0x7fa542854bfc00, 0x17d22c6897d000, 0x13895295239000, 0x1044aa4410000, 0x7c2a44a87c000,
    0x1011ab1010000, 0x1124444910000, 0x175455d00000, 0x7fe28ffc0000, 0x17c007d00000,
    0x1396d3900000, 0x10aa1000000, 0x7c447c00000, 0x10281000000, 0x11291000000,
    0x17d0000000, 0x7ffc000000, 0x17d0000000, 0x1390000000, 0x100000000,
    0x7c0000000, 0x100000000, 0x100000000, 0, 0]
  | 31 => [
    0, 0x100000000, 0x380000000, 0x440000000, 0xd60000000,
    0x1450000000, 0x3938000000, 0x4384000000, 0xd7d6000000, 0x14285000000,
    0x3b83b800000, 0x45294400000, 0xd644d600000, 0x144ee4500000, 0x393459380000,
    0x439453840000, 0xd7628dd60000, 0x1421450850000, 0x3bae44ebb8000, 0x4515ef5144000,
    0xd62a44a8d6000, 0x14454aa5445000, 0x39095295213800, 0x43d22c68978400, 0xd72d428569d600,
    0x142502c68148500, 0x3b96d52956d3b80, 0x455528442955440, 0xd66a45ab44acd60, 0x14482a9012a82450,
    0x391ef2a28a9ef138, 0x43a92d56d5692b84, 0xd7000001000001d6, 0x43a92d56d5692b84, 0x391ef2a28a9ef138,
    0x14482a9012a82450, 0xd66a45ab44acd60, 0x455528442955440, 0x3b96d52956d3b80, 0x142502c68148500,
    0xd72d428569d600, 0x43d22c68978400, 0x39095295213800, 0x14454aa5445000, 0xd62a44a8d6000,
    0x4515ef5144000, 0x3bae44ebb8000, 0x1421450850000, 0xd7628dd60000, 0x439453840000,
    0x393459380000, 0x144ee4500000, 0xd644d600000, 0x45294400000, 0x3b83b800000,
    0x14285000000, 0xd7d6000000, 0x4384000000, 0x3938000000, 0x1450000000,
    0xd60000000, 0x440000000, 0x380000000, 0x100000000, 0]
  | 32 => [
    0x100000000, 0x100000000, 0x280000000, 0x440000000, 0x920000000,
    0x1ef0000000, 0x2928000000, 0x4924000000, 0x96d2000000, 0x1caa7000000,
    0x2ec6e800000, 0x4729c400000, 0x92449200000, 0x1ecee6f00000, 0x292009280000,
    0x499453240000, 0x96628cd20000, 0x1c89452270000, 0x2eaa00aae8000, 0x471f6df1c4000,
    0x923e44f892000, 0x1ec54aa546f000, 0x29095295212800, 0x49522c68952400, 0x963d428578d200,
    0x1caf02c681ea700, 0x2e93d5295792e80, 0x4757284429d5c40, 0x922a44aa44a8920, 0x1ec80a9012a026f0,
    0x295ab2a28a9ab528, 0x49a92d5455692b24, 0x196000001000000d3, 0x49a92d5455692b24, 0x295ab2a28a9ab528,
    0x1ec80a9012a026f0, 0x922a44aa44a8920, 0x4757284429d5c40, 0x2e93d5295792e80, 0x1caf02c681ea700,
    0x963d428578d200, 0x49522c68952400, 0x29095295212800, 0x1ec54aa546f000, 0x923e44f892000,
    0x471f6df1c4000, 0x2eaa00aae8000, 0x1c89452270000, 0x96628cd20000, 0x499453240000,
    0x292009280000, 0x1ecee6f00000, 0x92449200000, 0x4729c400000, 0x2ec6e800000,
    0x1caa7000000, 0x96d2000000, 0x4924000000, 0x2928000000, 0x1ef0000000,
    0x920000000, 0x440000000, 0x280000000, 0x100000000, 0x100000000]
  | _ => []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem board_transition (t : Fin 32) :
    board (t.val + 1) = stepBoard (board t.val) := by
  fin_cases t <;> decide +kernel

def gridCell (t : ℕ) (x y : ℤ) : Bool := cellAt (board t) x y

theorem gridCell_outside (t : ℕ) (i j : ℤ)
    (h : i < -32 ∨ 32 < i ∨ j < -32 ∨ 32 < j) :
    gridCell t i j = false := by
  by_cases hx : i < -32 ∨ 32 < i
  · simp [gridCell, cellAt, hx]
  · have hy : j < -32 ∨ 32 < j := by omega
    simp [gridCell, cellAt, rowAt, hx, hy]

private theorem cellAt_in (rows : List ℕ) (x y : ℤ) (hx₁ : -32 ≤ x) (hx₂ : x ≤ 32) :
    cellAt rows x y = (rowAt rows y).testBit (x + 32).toNat := by
  have hx : ¬ (x < -32 ∨ 32 < x) := by omega
  simp [cellAt, hx]

private theorem rowAt_step (rows : List ℕ) (y : ℤ) (hy₁ : -32 ≤ y) (hy₂ : y ≤ 32) :
    rowAt (stepBoard rows) y = stepRow rows y % 2 ^ 65 := by
  have hy : ¬ (y < -32 ∨ 32 < y) := by omega
  have hyIndex : (y + 32).toNat < 65 := by omega
  have hyCast : (((y + 32).toNat : ℕ) : ℤ) - 32 = y := by omega
  rw [rowAt, if_neg hy, stepBoard, List.getElem?_map, List.getElem?_range hyIndex]
  simp only [Option.map_some, Option.getD_some, hyCast]

private theorem rowAt_small (rows : List ℕ) (y : ℤ) : rowAt rows y < 2 ^ 65 := by
  unfold rowAt
  split
  · decide
  · exact Nat.mod_lt _ (by decide)

private theorem leftBit (rows : List ℕ) (x y : ℤ) (hx₁ : -32 ≤ x) (hx₂ : x ≤ 32) :
    ((rowAt rows y) <<< 1).testBit (x + 32).toNat = cellAt rows (x - 1) y := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : x = -32
  · subst x
    simp [cellAt]
  · have hx : -32 ≤ x - 1 := by omega
    have hk : 1 ≤ (x + 32).toNat := by omega
    have hidx : (x + 32).toNat - 1 = (x - 1 + 32).toNat := by omega
    simp only [hk, decide_true, Bool.true_and, hidx, cellAt_in rows _ y hx (by omega)]

private theorem rightBit (rows : List ℕ) (x y : ℤ) (hx₁ : -32 ≤ x) (hx₂ : x ≤ 32) :
    ((rowAt rows y) >>> 1).testBit (x + 32).toNat = cellAt rows (x + 1) y := by
  rw [Nat.testBit_shiftRight]
  by_cases h : x = 32
  · subst x
    change (rowAt rows y).testBit 65 = cellAt rows 33 y
    rw [Nat.testBit_lt_two_pow (rowAt_small rows y)]
    simp [cellAt]
  · have hidx : 1 + (x + 32).toNat = (x + 1 + 32).toNat := by omega
    rw [hidx, cellAt_in rows _ y (by omega) (by omega)]

theorem gridCell_zero (i j : ℤ) : gridCell 0 i j = decide (i = 0 ∧ j = 0) := by
  by_cases hi : i < -32 ∨ 32 < i
  · have hi0 : i ≠ 0 := by omega
    simp [gridCell, cellAt, hi, hi0]
  by_cases hj : j < -32 ∨ 32 < j
  · have hj0 : j ≠ 0 := by omega
    simp [gridCell, cellAt, rowAt, hi, hj, hj0]
  have hjIndex : (j + 32).toNat < 65 := by omega
  have hj0 : (j + 32).toNat = 32 ↔ j = 0 := by omega
  have hi0 : 32 = (i + 32).toNat ↔ i = 0 := by omega
  simp only [gridCell, board, cellAt, hi, rowAt, hj, if_false, initialBoard,
    List.getElem?_map, List.getElem?_range hjIndex, Option.map_some, Option.getD_some, hj0]
  by_cases h : j = 0
  · simp only [h, if_true, and_true,
      Nat.mod_eq_of_lt (by decide : (2 : ℕ) ^ 32 < 2 ^ 65), Nat.testBit_two_pow, hi0]
  · simp [h]

theorem gridCell_succ (t : ℕ) (i j : ℤ) (ht : t < 32)
    (hi₁ : -32 ≤ i) (hi₂ : i ≤ 32) (hj₁ : -32 ≤ j) (hj₂ : j ≤ 32) :
    gridCell (t + 1) i j =
      (782 : ℕ).testBit ((gridCell t i j).toNat + 2 *
        ((gridCell t (i + 1) j).toNat + (gridCell t (i - 1) j).toNat +
         (gridCell t i (j + 1)).toNat + (gridCell t i (j - 1)).toNat)) := by
  simp only [gridCell, board_transition ⟨t, ht⟩]
  rw [cellAt_in _ i j hi₁ hi₂, rowAt_step _ j hj₁ hj₂]
  have hk : (i + 32).toNat < 65 := by omega
  simp only [stepRow, Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and,
    Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
    leftBit (board t) i j hi₁ hi₂, rightBit (board t) i j hi₁ hi₂,
    ← cellAt_in (board t) i j hi₁ hi₂,
    ← cellAt_in (board t) i (j + 1) hi₁ hi₂,
    ← cellAt_in (board t) i (j - 1) hi₁ hi₂]
  cases cellAt (board t) i j <;>
    cases cellAt (board t) (i + 1) j <;>
    cases cellAt (board t) (i - 1) j <;>
    cases cellAt (board t) i (j + 1) <;>
    cases cellAt (board t) i (j - 1) <;> decide

end A284025

namespace A284025

open OMA.S_oeis_a284025

/-- The state is off outside the square allowed by the speed of propagation. -/
theorem cell782_outside (t : ℕ) (i j : ℤ)
    (hout : i < -(t : ℤ) ∨ (t : ℤ) < i ∨ j < -(t : ℤ) ∨ (t : ℤ) < j) :
    cell 782 t i j = false := by
  induction t generalizing i j with
  | zero =>
    simp only [cell, decide_eq_false_iff_not]
    omega
  | succ t ih =>
    have hcenter := ih i j (by omega)
    have hright := ih (i + 1) j (by omega)
    have hleft := ih (i - 1) j (by omega)
    have hup := ih i (j + 1) (by omega)
    have hdown := ih i (j - 1) (by omega)
    rw [cell]
    change (782 : ℕ).testBit ((cell 782 t i j).toNat +
      2 * ((cell 782 t (i + 1) j).toNat + (cell 782 t (i - 1) j).toNat +
        (cell 782 t i (j + 1)).toNat + (cell 782 t i (j - 1)).toNat)) = false
    rw [hcenter, hright, hleft, hup, hdown]
    decide

/-- A zero-extended grid agrees with the infinite lattice until the support reaches its boundary. -/
theorem grid_eq_cell {r : ℕ} (f : ℕ → ℤ → ℤ → Bool)
    (houtside : ∀ (t : ℕ) (i j : ℤ),
      i < -(r : ℤ) ∨ (r : ℤ) < i ∨ j < -(r : ℤ) ∨ (r : ℤ) < j → f t i j = false)
    (hzero : ∀ i j : ℤ, f 0 i j = decide (i = 0 ∧ j = 0))
    (hstep : ∀ (t : ℕ) (i j : ℤ), t < r →
      -(r : ℤ) ≤ i → i ≤ (r : ℤ) → -(r : ℤ) ≤ j → j ≤ (r : ℤ) →
      f (t + 1) i j = (782 : ℕ).testBit ((f t i j).toNat +
        2 * ((f t (i + 1) j).toNat + (f t (i - 1) j).toNat +
          (f t i (j + 1)).toNat + (f t i (j - 1)).toNat)))
    (t : ℕ) (i j : ℤ) (ht : t ≤ r) : f t i j = cell 782 t i j := by
  induction t generalizing i j with
  | zero => rw [hzero, cell]
  | succ t ih =>
    by_cases hout : i < -(r : ℤ) ∨ (r : ℤ) < i ∨ j < -(r : ℤ) ∨ (r : ℤ) < j
    · exact (houtside (t + 1) i j hout).trans (cell782_outside (t + 1) i j (by omega)).symm
    · have hlt : t < r := by omega
      have hle : t ≤ r := hlt.le
      rw [hstep t i j hlt (by omega) (by omega) (by omega) (by omega), cell,
        ih i j hle, ih (i + 1) j hle, ih (i - 1) j hle,
        ih i (j + 1) hle, ih i (j - 1) hle]

/-- The centered 65 by 65 grid computes the exact cells through time 32. -/
theorem gridCell_eq (t : ℕ) (i j : ℤ) (ht : t ≤ 32) :
    gridCell t i j = cell 782 t i j :=
  grid_eq_cell (r := 32) gridCell gridCell_outside gridCell_zero gridCell_succ t i j ht

end A284025

namespace A284025

open OMA.S_oeis_a284025

def axisValues : List ℤ :=
  [1, 11, 111, 1011, 10011, 110111, 1111111, 11101011, 111010011,
   1011110111, 10110111111, 101001101011, 1010010010011, 10110001110111,
   100110011111111, 1101100011101011, 11111000011010011, 111010000111110111,
   1110100011010111111, 10101000100001101011, 100010001000010010011,
   1100100010000001110111, 11000000000000011111111, 100000000000000011101011,
   1000000000000000011010011, 11000000000000000111110111, 110000000000000011010111111,
   1000000000000000100001101011, 10000000000000001000010010011,
   110000000000000010000001110111, 1100000000000000000000011111111,
   10000000000000000000000011101011, 100000000000000000000000011010011]

private def packedAxis (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if gridCell n (k : ℤ) 0 then (10 : ℤ) ^ (n - k) else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem axis_grid_certificate (n : Fin 33) :
    packedAxis n.val = axisValues[n.val]! := by
  fin_cases n <;> decide +kernel

theorem a_eq_axisValues (n : ℕ) (hn : n ≤ 32) : a n = axisValues[n]! := by
  calc
    a n = packedAxis n := by
      unfold a packedAxis
      apply Finset.sum_congr rfl
      intro k _
      rw [gridCell_eq n (k : ℤ) 0 hn]
    _ = axisValues[n]! := axis_grid_certificate ⟨n, by omega⟩

private theorem packedInitialGap (k : Fin 9) (hk : 2 ≤ k.val) :
    gridCell 22 (k.val : ℤ) 0 = false := by
  revert hk
  fin_cases k <;> decide +kernel

theorem axisInitialization :
    cell 782 22 1 0 = true ∧ cell 782 22 1 1 = true ∧
    (∀ k : ℕ, 2 ≤ k → k + 14 ≤ 22 → cell 782 22 (k : ℤ) 0 = false) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← gridCell_eq 22 1 0 (by decide)]
    decide +kernel
  · rw [← gridCell_eq 22 1 1 (by decide)]
    decide +kernel
  · intro k hk hkn
    rw [← gridCell_eq 22 (k : ℤ) 0 (by decide)]
    exact packedInitialGap ⟨k, by omega⟩ hk

end A284025

namespace A284025

open OMA.S_oeis_a284025 PowerSeries

private noncomputable def seriesDenominator : PowerSeries ℚ :=
  (X - 1) * (X + 1) * (10 * X - 1) * (X ^ 2 + 1) * (100 * X ^ 2 + 1) * (X ^ 4 + 1)

private noncomputable def seriesNumerator : PowerSeries ℚ :=
  100000000000000000000 * X ^ 32 + 101000000000000000000 * X ^ 30 + 1000000000000000000 * X ^ 28 +
  1010000000000000000 * X ^ 27 - 10000000000000000 * X ^ 26 - 9900000000000000 * X ^ 25 -
  100010001000000000000 * X ^ 24 - 101000000000000 * X ^ 23 - 101000099010000000000 * X ^ 22 -
  1010000000000 * X ^ 21 - 999999010000000000 * X ^ 20 - 1010000000000000000 * X ^ 19 +
  9999999900000000 * X ^ 18 + 9899990100000000 * X ^ 17 + 999900000000 * X ^ 16 +
  100990000000000 * X ^ 15 - 990100000000 * X ^ 14 - 100000000 * X ^ 13 -
  100000000 * X ^ 12 - 9999010000 * X ^ 11 - 1000000 * X ^ 10 - 99999900 * X ^ 9 +
  1000000 * X ^ 8 + 990001 * X ^ 7 + 101 * X ^ 6 + 101 * X ^ 5 + X ^ 4 + X ^ 3 +
  101 * X ^ 2 + X + 1

private theorem seriesDenominator_sparse :
    seriesDenominator =
      1 - C (10 : ℚ) * X ^ 1 + C (100 : ℚ) * X ^ 2 - C (1000 : ℚ) * X ^ 3 - X ^ 8 +
        C (10 : ℚ) * X ^ 9 - C (100 : ℚ) * X ^ 10 + C (1000 : ℚ) * X ^ 11 := by
  simp only [seriesDenominator, map_ofNat]
  ring

/-- Extract the coefficient of each sparse term before doing the finite arithmetic. -/
private theorem tabulated_coefficients :
    ∀ i : Fin 33,
      coeff i.val (mk (fun j => ((axisValues[j]! : ℤ) : ℚ)) * seriesDenominator) =
        coeff i.val seriesNumerator := by
  simp only [seriesDenominator_sparse, seriesNumerator,
    ← map_ofNat (C : ℚ →+* PowerSeries ℚ), mul_add, mul_sub, mul_one, ← mul_assoc,
    map_add, map_sub, coeff_mul_X_pow', coeff_mul_C, coeff_mk,
    coeff_C, coeff_X_pow, coeff_X, coeff_one]
  decide +kernel

/-- Each product coefficient through degree 32 depends only on the checked axis values. -/
theorem coefficients_from_axisValues
    (ha : ∀ n : ℕ, n ≤ 32 → a n = axisValues[n]!) :
    ∀ n : ℕ, n ≤ 32 →
      coeff n (mk (fun j => (a j : ℚ)) * seriesDenominator) = coeff n seriesNumerator := by
  intro n hn
  have hrepl :
      coeff n (mk (fun j => (a j : ℚ)) * seriesDenominator) =
        coeff n (mk (fun j => ((axisValues[j]! : ℤ) : ℚ)) * seriesDenominator) := by
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have hpSum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hpn : p.1 ≤ 32 := by omega
    simp only [coeff_mk, ha p.1 hpn]
  exact hrepl.trans (tabulated_coefficients ⟨n, by omega⟩)

end A284025

theorem OMA.solution : OMA.R_oeis_a284025_R1.H3 := by

  obtain ⟨hAdjacent, hDiagonal, hGap⟩ := A284025.axisInitialization

  exact ⟨hAdjacent, hDiagonal, hGap, A284025.coefficients_from_axisValues A284025.a_eq_axisValues⟩
