/**
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 */

// Driver for the specifications in this directory: cpp2v only keeps what is
// reachable from this file, so it must use everything that they rely on.
#include <thread>

template std::thread::thread(void (*&)());
template std::thread::thread(void (&)());

void use_thread(std::thread &t) { t.join(); }

bool use_id(std::thread::id a, std::thread::id b) {
  a = b;
  a = std::thread::id();
  return a == b;
}

std::size_t use_hash(std::thread::id a) { return std::hash<std::thread::id>()(a); }

using std::this_thread::get_id;
using std::this_thread::yield;
