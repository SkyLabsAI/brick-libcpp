/**
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 */

// Driver for the specifications in this directory: cpp2v only keeps what is
// reachable from this file, so it must use everything that they rely on.
#include <iostream>

void use_ostream() { std::cout << "" << 0 << 0ul << std::endl; }

void use_istream(int &n) { std::cin >> n; }
